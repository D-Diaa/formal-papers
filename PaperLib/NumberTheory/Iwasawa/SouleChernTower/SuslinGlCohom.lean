/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/
module

public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import PaperLib.Algebra.KTheory.QuillenFiniteField.AdamsOrder
public import PaperLib.Algebra.KTheory.QuillenPlus.CoprimeLocalizationAlgebra
public import PaperLib.NumberTheory.Iwasawa.SouleChern.TorusWeyl
public import PaperLib.NumberTheory.Iwasawa.SouleChernTower.AlgClosedTorus
public import PaperLib.NumberTheory.Iwasawa.SouleChernTower.FiniteFieldChern

import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring

/-!
# Quillen's Finite-Field and Suslin's Algebraically Closed Mod-`r^m` Cohomology of `GL_N`

Building on `TorusWeyl`, `AdamsOrder`, `CoprimeLocalizationAlgebra`, `GlMonomialSylow`,
`TorusWeylCohomology`, `AlgClosedTorus`, and `FiniteFieldChern`, this module establishes:
1. Filtered colimit to `𝔽̄_q = AlgebraicClosure 𝔽_q` (Suslin rigidity input): exhausting `𝔽̄_q` by
   Frobenius-fixed subfields `F_d = {x | x^(q^d) = x}` yields the full torus detection isomorphism
   `H^k(GL_N(𝔽̄_q); ZMod (r^m)) ≃ₗ H^k(T_N(𝔽̄_q); ZMod (r^m))^{S_N}`, vanishing of all odd mod-`r^m`
   cohomology of `GL_N(𝔽̄_q)`, the full polynomial ring isomorphism
   `(ZMod (r^m))[c_1, …, c_N] ≃ₐ H^{2*}(GL_N(𝔽̄_q); ZMod (r^m))`, stabilization, Galois and
   Frobenius equivariance (`σ^* c_i = χ_{cyc}(σ)^i • c_i`), and `m + 1 → m` modulus coherence,
   together with the characteristic-`0`/general algebraically closed `F̄` (`(r : F̄) ≠ 0`) bridge.
2. Concrete non-vacuous ground witnesses over `ZMod 7` and `ZMod 11`, and sharpness
   counterexamples for `r = 2`, `F = ZMod 2`, and `r ∤ q - 1`.
-/

public noncomputable section

open CategoryTheory Limits MonoidalCategory Rep groupCohomology Matrix
open Rep.FiniteCyclicGroup
open PaperLib.NumberTheory.Iwasawa.SouleChern.Simplicial
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.CyclicCohomologyRing
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.CyclicTorusKunneth
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.SelfInjectiveLimits
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.GlMonomialSylow
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.TorusKunnethBase
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.TorusWeylCohomology
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.AlgClosedTorus
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.FiniteFieldChern

namespace PaperLib.NumberTheory.Iwasawa.SouleChernTower.SuslinGlCohom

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
  subst h
  rfl

private theorem map_resTrivialSelf_eq {k G₁ G₂ : Type u} [CommRing k] [Group G₁] [Group G₂]
    (φ : G₁ →* G₂) (n : ℕ) (x : groupCohomology (Rep.trivial k G₂ k) n) :
    groupCohomology.map φ (resTrivialSelf k φ) n x =
      groupCohomology.map φ (𝟙 (Rep.trivial k G₁ k)) n x := by
  have h : resTrivialSelf k φ =
      (𝟙 (Rep.trivial k G₁ k) : Rep.res φ (Rep.trivial k G₂ k) ⟶ Rep.trivial k G₁ k) :=
    Rep.hom_ext <| Representation.IntertwiningMap.ext <| LinearMap.ext fun _ ↦ rfl
  rw [h]

private theorem map_resTrivialHom_eq {k G₁ G₂ : Type u} [CommRing k] [Group G₁] [Group G₂]
    (φ : G₁ →* G₂) (n : ℕ) (x : groupCohomology (Rep.trivial k G₂ k) n) :
    groupCohomology.map φ (resTrivialHom (k := k) φ k) n x =
      groupCohomology.map φ (𝟙 (Rep.trivial k G₁ k)) n x := by
  have h : resTrivialHom (k := k) φ k =
      (𝟙 (Rep.trivial k G₁ k) : Rep.res φ (Rep.trivial k G₂ k) ⟶ Rep.trivial k G₁ k) :=
    Rep.hom_ext <| Representation.IntertwiningMap.ext <| LinearMap.ext fun _ ↦ rfl
  rw [h]

private theorem mapIso_inv_eq {k G₁ G₂ : Type u} [CommRing k] [Group G₁] [Group G₂]
    (e : G₁ ≃* G₂) (n : ℕ) (x : groupCohomology (Rep.trivial k G₂ k) n) :
    (groupCohomology.mapIso (A := Rep.trivial k G₂ k) (B := Rep.trivial k G₁ k)
      e (LinearEquiv.refl k k) (fun _ ↦ rfl) n).inv x =
      groupCohomology.map e.toMonoidHom (𝟙 (Rep.trivial k G₁ k)) n x :=
  ConcreteCategory.congr_hom (groupCohomology.map_congr rfl (LinearMap.ext fun _ ↦ rfl) n) x

private theorem directSum_finset_sum_apply' {k G : Type u} [CommRing k] [Group G] {ι : Type*}
    (s : Finset ι) (f : ι → CohomologyRing k G) (j : ℕ) :
    (∑ i ∈ s, f i) j = ∑ i ∈ s, f i j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private theorem cohomologyRingMap_apply' {k G₁ G₂ : Type u} [CommRing k] [Group G₁] [Group G₂]
    (φ : G₁ →* G₂) (a : CohomologyRing k G₂) (j : ℕ) :
    (cohomologyRingMap (k := k) φ a) j =
      groupCohomology.map φ (𝟙 (Rep.trivial k G₁ k)) j (a j) := by
  classical
  conv_lhs => rw [← DirectSum.sum_support_of a]
  rw [map_sum, directSum_finset_sum_apply']
  by_cases hj : j ∈ a.support
  · rw [Finset.sum_eq_single j]
    · rw [cohomologyRingMap_of, DirectSum.of_eq_same]
    · intro i _ hne
      rw [cohomologyRingMap_of]
      exact DirectSum.of_eq_of_ne _ _ _ hne.symm
    · intro hm
      exact absurd hj hm
  · rw [Finset.sum_eq_zero, (DFinsupp.notMem_support_iff).mp hj, map_zero]
    intro i hi
    rw [cohomologyRingMap_of]
    exact DirectSum.of_eq_of_ne _ _ _ fun h ↦ hj (h ▸ hi)

private theorem permTorusHom_eq_torusWeylHom (F : Type) [Field F] (N : ℕ) (w : Equiv.Perm (Fin N)) :
    permTorusHom Fˣ N w = torusWeylHom F N w :=
  MonoidHom.ext fun u ↦ (torusWeylHom_apply F N w u).symm

/-! ### 1. Filtered Colimit to `𝔽̄_q` (Suslin Rigidity Input) and General `F̄` -/

section AlgClosedGlColimit

/-- The Frobenius-fixed subfield `F_d = {x ∈ AlgebraicClosure Fq | x^(q^d) = x}` for `d : ℕ+`
(`\label{def:sct-srg-frob-tower}`). -/
def frobeniusFixedSubfield (Fq : Type) [Field Fq] [Fintype Fq] (d : ℕ+) :
    Subfield (AlgebraicClosure Fq) where
  carrier := {x | (FiniteField.frobeniusAlgHom Fq (AlgebraicClosure Fq) ^ d.val) x = x}
  mul_mem' {a b} ha hb := by
    change (FiniteField.frobeniusAlgHom Fq (AlgebraicClosure Fq) ^ d.val) (a * b) = a * b
    rw [map_mul, show _ = a from ha, show _ = b from hb]
  one_mem' := map_one _
  add_mem' {a b} ha hb := by
    change (FiniteField.frobeniusAlgHom Fq (AlgebraicClosure Fq) ^ d.val) (a + b) = a + b
    rw [map_add, show _ = a from ha, show _ = b from hb]
  zero_mem' := map_zero _
  neg_mem' {a} ha := by
    change (FiniteField.frobeniusAlgHom Fq (AlgebraicClosure Fq) ^ d.val) (-a) = -a
    rw [map_neg, show _ = a from ha]
  inv_mem' {a} ha := by
    change (FiniteField.frobeniusAlgHom Fq (AlgebraicClosure Fq) ^ d.val) a⁻¹ = a⁻¹
    rw [map_inv₀, show _ = a from ha]

theorem mem_frobeniusFixedSubfield_iff {Fq : Type} [Field Fq] [Fintype Fq] (d : ℕ+)
    (x : AlgebraicClosure Fq) :
    x ∈ frobeniusFixedSubfield Fq d ↔ x ^ (Fintype.card Fq ^ d.val) = x := by
  change (FiniteField.frobeniusAlgHom Fq (AlgebraicClosure Fq) ^ d.val) x = x ↔ _
  rw [AlgHom.coe_pow, FiniteField.coe_frobeniusAlgHom, pow_iterate]

/-- Every `frobeniusFixedSubfield Fq d` is finite of exact cardinality `|Fq| ^ d`
(`\label{prop:sct-srg-frob-tower}`). -/
theorem frobeniusFixedSubfield_finite_card (Fq : Type) [Field Fq] [Fintype Fq] (d : ℕ+) :
    ∃ _ : Fintype (frobeniusFixedSubfield Fq d),
      Fintype.card (frobeniusFixedSubfield Fq d) = Fintype.card Fq ^ d.val := by
  set q := Fintype.card Fq
  have hq_gt : 1 < q := Fintype.one_lt_card
  have hqd_gt : 1 < q ^ d.val := one_lt_pow₀ hq_gt d.ne_zero
  obtain ⟨p, _, f, _, hq_eq⟩ := FiniteField.card' Fq
  have : CharP (AlgebraicClosure Fq) p := charP_of_injective_algebraMap' Fq p
  let P : Polynomial (AlgebraicClosure Fq) := Polynomial.X ^ (q ^ d.val) - Polynomial.X
  have hP_ne : P ≠ 0 := fun h0 ↦ by
    have hc := congrArg (fun f : Polynomial (AlgebraicClosure Fq) ↦ f.coeff 1) h0
    simp [P, Ne.symm hqd_gt.ne'] at hc
  have hP_deg : P.natDegree = q ^ d.val := by
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
    · exact Polynomial.natDegree_X_pow _
    · rw [Polynomial.natDegree_X, Polynomial.natDegree_X_pow]
      exact hqd_gt
  have hqd_zero : ((q ^ d.val : ℕ) : AlgebraicClosure Fq) = 0 := by
    rw [CharP.cast_eq_zero_iff (AlgebraicClosure Fq) p]
    change p ∣ Fintype.card Fq ^ d.val
    rw [hq_eq, ← pow_mul]
    exact dvd_pow_self p (mul_ne_zero f.ne_zero d.ne_zero)
  have hP_sep : P.Separable := by
    rw [Polynomial.Separable]
    refine ⟨0, -1, ?_⟩
    have hder : Polynomial.derivative P = -1 := by
      simp only [P, Polynomial.derivative_sub, Polynomial.derivative_X_pow, Polynomial.derivative_X,
        hqd_zero, Polynomial.C_0, zero_mul, zero_sub]
    rw [hder]
    ring
  have hroots_card : P.roots.card = q ^ d.val := by
    rw [(IsAlgClosed.splits P).natDegree_eq_card_roots.symm, hP_deg]
  let S : Finset (AlgebraicClosure Fq) := ⟨P.roots, Polynomial.nodup_roots hP_sep⟩
  let e : frobeniusFixedSubfield Fq d ≃ S :=
    { toFun := fun ⟨x, hx⟩ ↦ ⟨x, by
        change x ∈ P.roots
        rw [Polynomial.mem_roots hP_ne, Polynomial.IsRoot, Polynomial.eval_sub,
          Polynomial.eval_pow, Polynomial.eval_X, sub_eq_zero]
        exact (mem_frobeniusFixedSubfield_iff d x).mp hx⟩
      invFun := fun ⟨x, hx⟩ ↦ ⟨x, (mem_frobeniusFixedSubfield_iff d x).mpr (by
        have h1 := (Polynomial.mem_roots hP_ne).mp hx
        simpa [P, Polynomial.IsRoot, sub_eq_zero] using h1)⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let : Fintype (frobeniusFixedSubfield Fq d) := Fintype.ofEquiv S e.symm
  refine ⟨inferInstance, ?_⟩
  rw [Fintype.card_congr e, Fintype.card_coe]
  exact hroots_card

theorem frobeniusFixedSubfield_mono_dvd (Fq : Type) [Field Fq] [Fintype Fq] {d₁ d₂ : ℕ+}
    (hd : d₁ ∣ d₂) : frobeniusFixedSubfield Fq d₁ ≤ frobeniusFixedSubfield Fq d₂ := by
  intro x hx
  rw [mem_frobeniusFixedSubfield_iff] at hx ⊢
  obtain ⟨t, rfl⟩ := hd
  change x ^ (Fintype.card Fq ^ (d₁.val * t.val)) = x
  induction ht : t.val generalizing t with
  | zero => exact absurd ht t.ne_zero
  | succ k ih =>
    cases k with
    | zero => simpa [ht] using hx
    | succ k' =>
      have hpow : Fintype.card Fq ^ (d₁.val * (k' + 1 + 1)) =
          Fintype.card Fq ^ (d₁.val * (k' + 1)) * Fintype.card Fq ^ d₁.val := by
        rw [← pow_add, mul_add, mul_one]
      rw [hpow, pow_mul, ih (⟨k' + 1, Nat.succ_pos k'⟩ : ℕ+) rfl, hx]

theorem frobeniusFixedSubfield_iSup_eq_top (Fq : Type) [Field Fq] [Fintype Fq] :
    ⨆ d : ℕ+, frobeniusFixedSubfield Fq d = ⊤ := by
  rw [eq_top_iff]
  intro x _
  let K : IntermediateField Fq (AlgebraicClosure Fq) := IntermediateField.adjoin Fq {x}
  have hfin : FiniteDimensional Fq K :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsAlgebraic.isAlgebraic x).isIntegral
  have : Finite K := Module.finite_of_finite Fq
  let : Fintype K := Fintype.ofFinite K
  let d : ℕ+ := ⟨Module.finrank Fq K, Module.finrank_pos⟩
  refine le_iSup (frobeniusFixedSubfield Fq) d ((mem_frobeniusFixedSubfield_iff d x).mpr ?_)
  let xK : K := ⟨x, IntermediateField.subset_adjoin Fq {x} (Set.mem_singleton x)⟩
  have hcard : Fintype.card K = Fintype.card Fq ^ d.val := Module.card_eq_pow_finrank
  have hpow : xK ^ (Fintype.card K) = xK := FiniteField.pow_card xK
  rw [hcard] at hpow
  exact congrArg Subtype.val hpow

/-- Subgroup `GL_N(F_d) ≤ GL_N(AlgebraicClosure Fq)` (`\label{def:sct-srg-frob-tower}`). -/
def glFrobeniusSubgroup (Fq : Type) [Field Fq] [Fintype Fq] (N : ℕ) (d : ℕ+) :
    Subgroup (GL (Fin N) (AlgebraicClosure Fq)) :=
  (GeneralLinearGroup.map (n := Fin N) (frobeniusFixedSubfield Fq d).subtype).range

private def glFrobDiagHom (Fq : Type) [Field Fq] [Fintype Fq] (N : ℕ) (d : ℕ+) :
    (Fin N → (frobeniusFixedSubfield Fq d)ˣ) →* glFrobeniusSubgroup Fq N d :=
  (MonoidHom.rangeRestrict (GeneralLinearGroup.map (n := Fin N)
    (frobeniusFixedSubfield Fq d).subtype)).comp
    (diagonalTorusHom (frobeniusFixedSubfield Fq d) N)

/-- Subgroup `T_N(F_d) ≤ T_N(AlgebraicClosure Fq)` (`\label{def:sct-srg-frob-tower}`). -/
def torusFrobeniusSubgroup (Fq : Type) [Field Fq] [Fintype Fq] (N : ℕ) (d : ℕ+) :
    Subgroup (Fin N → (AlgebraicClosure Fq)ˣ) :=
  (piMapMonoidHom fun _ : Fin N ↦
    Units.map (frobeniusFixedSubfield Fq d).subtype.toMonoidHom).range

private theorem glFrobeniusSubgroup_directed (Fq : Type) [Field Fq] [Fintype Fq] (N : ℕ) :
    Directed (· ≤ ·) (glFrobeniusSubgroup Fq N) := fun d₁ d₂ ↦ by
  refine ⟨d₁ * d₂, ?_, ?_⟩
  · rintro _ ⟨A, rfl⟩
    let inc := Subfield.inclusion (frobeniusFixedSubfield_mono_dvd Fq (dvd_mul_right d₁ d₂))
    exact ⟨GeneralLinearGroup.map inc A, Units.ext (Matrix.ext fun _ _ ↦ rfl)⟩
  · rintro _ ⟨A, rfl⟩
    let inc := Subfield.inclusion (frobeniusFixedSubfield_mono_dvd Fq (dvd_mul_left d₂ d₁))
    exact ⟨GeneralLinearGroup.map inc A, Units.ext (Matrix.ext fun _ _ ↦ rfl)⟩

private theorem glFrobeniusSubgroup_iSup_eq_top (Fq : Type) [Field Fq] [Fintype Fq] (N : ℕ) :
    ⨆ d : ℕ+, glFrobeniusSubgroup Fq N d = ⊤ := by
  rw [eq_top_iff]
  intro A _
  have hmem : ∀ i j : Fin N, ∃ d : ℕ+,
      (A : Matrix (Fin N) (Fin N) (AlgebraicClosure Fq)) i j ∈ frobeniusFixedSubfield Fq d := by
    intro i j
    have h1 : (A : Matrix (Fin N) (Fin N) (AlgebraicClosure Fq)) i j ∈
        ⨆ d : ℕ+, frobeniusFixedSubfield Fq d := by
      rw [frobeniusFixedSubfield_iSup_eq_top]
      trivial
    exact (Subfield.mem_iSup_of_directed
      (fun a b ↦ ⟨a * b, frobeniusFixedSubfield_mono_dvd Fq (dvd_mul_right a b),
        frobeniusFixedSubfield_mono_dvd Fq (dvd_mul_left b a)⟩)).mp h1
  choose df hdf using hmem
  let d : ℕ+ := ∏ p : Fin N × Fin N, df p.1 p.2
  have hA_mem : ∀ i j : Fin N,
      (A : Matrix (Fin N) (Fin N) (AlgebraicClosure Fq)) i j ∈ frobeniusFixedSubfield Fq d :=
    fun i j ↦ frobeniusFixedSubfield_mono_dvd Fq
      (Finset.dvd_prod_of_mem (fun p : Fin N × Fin N ↦ df p.1 p.2) (Finset.mem_univ (i, j)))
      (hdf i j)
  let M : Matrix (Fin N) (Fin N) (frobeniusFixedSubfield Fq d) :=
    Matrix.of fun i j ↦ ⟨(A : Matrix _ _ _) i j, hA_mem i j⟩
  have hdet_ne : M.det ≠ 0 := by
    intro h0
    have h1 : (A : Matrix (Fin N) (Fin N) (AlgebraicClosure Fq)).det = 0 := by
      have hmap := RingHom.map_det (frobeniusFixedSubfield Fq d).subtype M
      rw [h0, map_zero] at hmap
      exact hmap.symm
    exact A.det.ne_zero h1
  let B : GL (Fin N) (frobeniusFixedSubfield Fq d) := GeneralLinearGroup.mkOfDetNeZero M hdet_ne
  exact Subgroup.mem_iSup_of_mem d ⟨B, Units.ext (Matrix.ext fun i j ↦ rfl)⟩

private theorem torusFrobeniusSubgroup_directed (Fq : Type) [Field Fq] [Fintype Fq] (N : ℕ) :
    Directed (· ≤ ·) (torusFrobeniusSubgroup Fq N) := fun d₁ d₂ ↦ by
  refine ⟨d₁ * d₂, ?_, ?_⟩
  · rintro _ ⟨u, rfl⟩
    let inc := Subfield.inclusion (frobeniusFixedSubfield_mono_dvd Fq (dvd_mul_right d₁ d₂))
    exact ⟨fun i ↦ Units.map inc.toMonoidHom (u i), funext fun _ ↦ Units.ext rfl⟩
  · rintro _ ⟨u, rfl⟩
    let inc := Subfield.inclusion (frobeniusFixedSubfield_mono_dvd Fq (dvd_mul_left d₂ d₁))
    exact ⟨fun i ↦ Units.map inc.toMonoidHom (u i), funext fun _ ↦ Units.ext rfl⟩

private theorem torusFrobeniusSubgroup_iSup_eq_top (Fq : Type) [Field Fq] [Fintype Fq] (N : ℕ) :
    ⨆ d : ℕ+, torusFrobeniusSubgroup Fq N d = ⊤ := by
  rw [eq_top_iff]
  intro u _
  have hmem : ∀ i : Fin N, ∃ d : ℕ+, (u i : AlgebraicClosure Fq) ∈ frobeniusFixedSubfield Fq d := by
    intro i
    have h1 : (u i : AlgebraicClosure Fq) ∈ ⨆ d : ℕ+, frobeniusFixedSubfield Fq d := by
      rw [frobeniusFixedSubfield_iSup_eq_top]
      trivial
    exact (Subfield.mem_iSup_of_directed
      (fun a b ↦ ⟨a * b, frobeniusFixedSubfield_mono_dvd Fq (dvd_mul_right a b),
        frobeniusFixedSubfield_mono_dvd Fq (dvd_mul_left b a)⟩)).mp h1
  choose df hdf using hmem
  let d : ℕ+ := ∏ i : Fin N, df i
  have hu_mem : ∀ i : Fin N, (u i : AlgebraicClosure Fq) ∈ frobeniusFixedSubfield Fq d :=
    fun i ↦ frobeniusFixedSubfield_mono_dvd Fq
      (Finset.dvd_prod_of_mem df (Finset.mem_univ i)) (hdf i)
  refine Subgroup.mem_iSup_of_mem d ⟨fun i ↦ Units.mk0 ⟨(u i : AlgebraicClosure Fq), hu_mem i⟩
    (fun h0 ↦ (u i).ne_zero (congrArg Subtype.val h0)), funext fun i ↦ Units.ext rfl⟩

private theorem glAlgClosedTorusDetection_injective {r m : ℕ} [Fact r.Prime] (hr2 : r ≠ 2)
    (hm : 1 ≤ m) {Fq : Type} [Field Fq] [Fintype Fq] (hdvd : r ∣ Fintype.card Fq - 1)
    (N : ℕ) (hNr : N < r) (k : ℕ) :
    Function.Injective
      ((groupCohomology.map (diagonalTorusHom (AlgebraicClosure Fq) N)
          (A := Rep.trivial (ZMod (r ^ m)) (GL (Fin N) (AlgebraicClosure Fq)) (ZMod (r ^ m)))
          (B := Rep.trivial (ZMod (r ^ m)) (Fin N → (AlgebraicClosure Fq)ˣ) (ZMod (r ^ m)))
          (𝟙 (Rep.trivial (ZMod (r ^ m)) (Fin N → (AlgebraicClosure Fq)ˣ) (ZMod (r ^ m))))
          k).hom.codRestrict
        (weylInvariantGroupCohomology (ZMod (r ^ m)) (AlgebraicClosure Fq) (ZMod (r ^ m)) N k)
        (mem_weylInvariantGroupCohomology_of_res (ZMod (r ^ m)) (AlgebraicClosure Fq)
          (ZMod (r ^ m)) N k)) := by
  have hr : r.Prime := Fact.out
  have : NeZero (r ^ m) := ⟨pow_ne_zero m hr.ne_zero⟩
  let Fbar := AlgebraicClosure Fq
  let eqGL := directedUnionCohomologyEquiv (k := ZMod (r ^ m))
    (glFrobeniusSubgroup_directed Fq N) (glFrobeniusSubgroup_iSup_eq_top Fq N) (ZMod (r ^ m)) k
  intro α β hαβ
  have hT : groupCohomology.map (diagonalTorusHom Fbar N)
        (𝟙 (Rep.trivial (ZMod (r ^ m)) (Fin N → Fbarˣ) (ZMod (r ^ m)))) k α =
      groupCohomology.map (diagonalTorusHom Fbar N)
        (𝟙 (Rep.trivial (ZMod (r ^ m)) (Fin N → Fbarˣ) (ZMod (r ^ m)))) k β :=
    congrArg Subtype.val hαβ
  apply eqGL.injective
  apply Subtype.ext
  funext d
  rw [directedUnionCohomologyEquiv_apply, directedUnionCohomologyEquiv_apply]
  obtain ⟨hfin, hcard⟩ := frobeniusFixedSubfield_finite_card Fq d
  let := hfin
  have hdvd_d : r ∣ Fintype.card (frobeniusFixedSubfield Fq d) - 1 := by
    rw [hcard]
    exact dvd_trans hdvd (Nat.sub_one_dvd_pow_sub_one (Fintype.card Fq) d.val)
  let eG : GL (Fin N) (frobeniusFixedSubfield Fq d) ≃* glFrobeniusSubgroup Fq N d :=
    MulEquiv.ofBijective (MonoidHom.rangeRestrict _)
      ⟨fun A B h ↦ Units.ext (Matrix.ext fun i j ↦ Subtype.ext (congrFun (congrFun
        (congrArg (fun X : GL (Fin N) Fbar ↦ (X : Matrix (Fin N) (Fin N) Fbar))
          (congrArg Subtype.val h)) i) j)),
       MonoidHom.rangeRestrict_surjective _⟩
  let isoG := groupCohomology.mapIso
    (A := Rep.trivial (ZMod (r ^ m)) (glFrobeniusSubgroup Fq N d) (ZMod (r ^ m)))
    (B := Rep.trivial (ZMod (r ^ m)) (GL (Fin N) (frobeniusFixedSubfield Fq d)) (ZMod (r ^ m)))
    eG (LinearEquiv.refl _ _) (fun _ ↦ rfl) k
  apply isoG.symm.toLinearEquiv.injective
  apply (glTorusDetectionEquiv hr2 hdvd_d (isUnit_zmod_pow_of_coprime hm) N hNr k).injective
  apply Subtype.ext
  rw [coe_glTorusDetectionEquiv_apply, coe_glTorusDetectionEquiv_apply]
  have hcomp :
      ∀ x : groupCohomology (Rep.trivial (ZMod (r ^ m)) (GL (Fin N) Fbar) (ZMod (r ^ m))) k,
      groupCohomology.map (diagonalTorusHom (frobeniusFixedSubfield Fq d) N)
          (𝟙 (Rep.trivial (ZMod (r ^ m)) (Fin N → (frobeniusFixedSubfield Fq d)ˣ) (ZMod (r ^ m))))
          k (isoG.inv (groupCohomology.map (glFrobeniusSubgroup Fq N d).subtype
            (resTrivialHom (glFrobeniusSubgroup Fq N d).subtype _) k x)) =
      groupCohomology.map (mapTorusUnits (frobeniusFixedSubfield Fq d).subtype N)
          (𝟙 (Rep.trivial (ZMod (r ^ m)) (Fin N → (frobeniusFixedSubfield Fq d)ˣ) (ZMod (r ^ m))))
          k (groupCohomology.map (diagonalTorusHom Fbar N)
            (𝟙 (Rep.trivial (ZMod (r ^ m)) (Fin N → Fbarˣ) (ZMod (r ^ m)))) k x) := fun x ↦ by
    have hsq : ((glFrobeniusSubgroup Fq N d).subtype.comp eG.toMonoidHom).comp
        (diagonalTorusHom (frobeniusFixedSubfield Fq d) N) =
        (diagonalTorusHom Fbar N).comp (mapTorusUnits (frobeniusFixedSubfield Fq d).subtype N) :=
      map_comp_diagonalTorusHom (frobeniusFixedSubfield Fq d).subtype N
    rw [mapIso_inv_eq, map_resTrivialHom_eq, map_comp_id_trivial, map_comp_id_trivial]
    have hassoc : (glFrobeniusSubgroup Fq N d).subtype.comp
        (eG.toMonoidHom.comp (diagonalTorusHom (frobeniusFixedSubfield Fq d) N)) =
        (diagonalTorusHom Fbar N).comp (mapTorusUnits (frobeniusFixedSubfield Fq d).subtype N) :=
      hsq
    rw [map_congr_id_trivial hassoc, ← map_comp_id_trivial]
  change groupCohomology.map (diagonalTorusHom (frobeniusFixedSubfield Fq d) N)
      (𝟙 (Rep.trivial (ZMod (r ^ m)) (Fin N → (frobeniusFixedSubfield Fq d)ˣ) (ZMod (r ^ m)))) k
      (isoG.inv (groupCohomology.map (glFrobeniusSubgroup Fq N d).subtype
        (resTrivialHom (glFrobeniusSubgroup Fq N d).subtype _) k α)) =
    groupCohomology.map (diagonalTorusHom (frobeniusFixedSubfield Fq d) N)
      (𝟙 (Rep.trivial (ZMod (r ^ m)) (Fin N → (frobeniusFixedSubfield Fq d)ˣ) (ZMod (r ^ m)))) k
      (isoG.inv (groupCohomology.map (glFrobeniusSubgroup Fq N d).subtype
        (resTrivialHom (glFrobeniusSubgroup Fq N d).subtype _) k β))
  rw [hcomp α, hcomp β, hT]

private theorem glAlgClosedTorusDetection_surjective {r m : ℕ} [Fact r.Prime] (hr2 : r ≠ 2)
    (hm : 1 ≤ m) {Fq : Type} [Field Fq] [Fintype Fq] (hdvd : r ∣ Fintype.card Fq - 1)
    (N : ℕ) (hNr : N < r) (k : ℕ) :
    Function.Surjective
      ((groupCohomology.map (diagonalTorusHom (AlgebraicClosure Fq) N)
          (A := Rep.trivial (ZMod (r ^ m)) (GL (Fin N) (AlgebraicClosure Fq)) (ZMod (r ^ m)))
          (B := Rep.trivial (ZMod (r ^ m)) (Fin N → (AlgebraicClosure Fq)ˣ) (ZMod (r ^ m)))
          (𝟙 (Rep.trivial (ZMod (r ^ m)) (Fin N → (AlgebraicClosure Fq)ˣ) (ZMod (r ^ m))))
          k).hom.codRestrict
        (weylInvariantGroupCohomology (ZMod (r ^ m)) (AlgebraicClosure Fq) (ZMod (r ^ m)) N k)
        (mem_weylInvariantGroupCohomology_of_res (ZMod (r ^ m)) (AlgebraicClosure Fq)
          (ZMod (r ^ m)) N k)) := by
  have hr : r.Prime := Fact.out
  have : NeZero (r ^ m) := ⟨pow_ne_zero m hr.ne_zero⟩
  let Fbar := AlgebraicClosure Fq
  intro ⟨η, hη⟩
  by_cases hN0 : N = 0
  · subst hN0
    let e0 : (Fin 0 → Fbarˣ) ≃* GL (Fin 0) Fbar :=
      MulEquiv.ofBijective (diagonalTorusHom Fbar 0)
        ⟨fun _ _ _ ↦ funext fun i ↦ Fin.elim0 i,
         fun A ↦ ⟨Fin.elim0, Units.ext (Matrix.ext fun i _ ↦ Fin.elim0 i)⟩⟩
    let iso0 := groupCohomology.mapIso
      (A := Rep.trivial (ZMod (r ^ m)) (GL (Fin 0) Fbar) (ZMod (r ^ m)))
      (B := Rep.trivial (ZMod (r ^ m)) (Fin 0 → Fbarˣ) (ZMod (r ^ m)))
      e0 (LinearEquiv.refl _ _) (fun _ ↦ rfl) k
    refine ⟨iso0.hom η, Subtype.ext ?_⟩
    have h1 := mapIso_inv_eq e0 k (iso0.hom η)
    rw [CategoryTheory.Iso.hom_inv_id_apply] at h1
    exact h1.symm
  have hNp : 0 < N := Nat.pos_of_ne_zero hN0
  let eqGL := directedUnionCohomologyEquiv (k := ZMod (r ^ m))
    (glFrobeniusSubgroup_directed Fq N) (glFrobeniusSubgroup_iSup_eq_top Fq N) (ZMod (r ^ m)) k
  let eqT := directedUnionCohomologyEquiv (k := ZMod (r ^ m))
    (torusFrobeniusSubgroup_directed Fq N) (torusFrobeniusSubgroup_iSup_eq_top Fq N)
    (ZMod (r ^ m)) k
  have hmkAlpha_ex : ∀ d : ℕ+,
      ∃ α : groupCohomology (Rep.trivial (ZMod (r ^ m))
          (glFrobeniusSubgroup Fq N d) (ZMod (r ^ m))) k,
        groupCohomology.map (glFrobDiagHom Fq N d)
          (𝟙 (Rep.trivial (ZMod (r ^ m)) (Fin N → (frobeniusFixedSubfield Fq d)ˣ) (ZMod (r ^ m))))
          k α =
        groupCohomology.map (mapTorusUnits (frobeniusFixedSubfield Fq d).subtype N)
          (𝟙 (Rep.trivial (ZMod (r ^ m)) (Fin N → (frobeniusFixedSubfield Fq d)ˣ) (ZMod (r ^ m))))
          k η :=
    fun d ↦ by
      obtain ⟨hfin, hcard⟩ := frobeniusFixedSubfield_finite_card Fq d
      let := hfin
      have hdvd_d : r ∣ Fintype.card (frobeniusFixedSubfield Fq d) - 1 := by
        rw [hcard]
        exact dvd_trans hdvd (Nat.sub_one_dvd_pow_sub_one (Fintype.card Fq) d.val)
      let eG : GL (Fin N) (frobeniusFixedSubfield Fq d) ≃* glFrobeniusSubgroup Fq N d :=
        MulEquiv.ofBijective (MonoidHom.rangeRestrict _)
          ⟨fun A B h ↦ Units.ext (Matrix.ext fun i j ↦ Subtype.ext (congrFun (congrFun
            (congrArg (fun X : GL (Fin N) Fbar ↦ (X : Matrix (Fin N) (Fin N) Fbar))
              (congrArg Subtype.val h)) i) j)),
           MonoidHom.rangeRestrict_surjective _⟩
      let ηd := groupCohomology.map (mapTorusUnits (frobeniusFixedSubfield Fq d).subtype N)
        (𝟙 (Rep.trivial (ZMod (r ^ m)) (Fin N → (frobeniusFixedSubfield Fq d)ˣ) (ZMod (r ^ m))))
        k η
      have hηd : ηd ∈ weylInvariantGroupCohomology (ZMod (r ^ m))
          (frobeniusFixedSubfield Fq d) (ZMod (r ^ m)) N k := fun w ↦ by
        have hsq : (mapTorusUnits (frobeniusFixedSubfield Fq d).subtype N).comp
            (torusWeylHom (frobeniusFixedSubfield Fq d) N w) =
            (torusWeylHom Fbar N w).comp
              (mapTorusUnits (frobeniusFixedSubfield Fq d).subtype N) :=
          MonoidHom.ext fun _ ↦ funext fun _ ↦ Units.ext rfl
        change groupCohomology.map (torusWeylHom (frobeniusFixedSubfield Fq d) N w)
            (𝟙 (Rep.trivial (ZMod (r ^ m)) (Fin N → (frobeniusFixedSubfield Fq d)ˣ)
              (ZMod (r ^ m)))) k ηd = ηd
        dsimp only [ηd]
        rw [map_comp_id_trivial, map_congr_id_trivial hsq, ← map_comp_id_trivial]
        congr 1
        exact hη w
      let β := (glTorusDetectionEquiv hr2 hdvd_d (isUnit_zmod_pow_of_coprime hm) N hNr k).symm
        ⟨ηd, hηd⟩
      let α := groupCohomology.map eG.symm.toMonoidHom
        (𝟙 (Rep.trivial (ZMod (r ^ m)) (glFrobeniusSubgroup Fq N d) (ZMod (r ^ m)))) k β
      refine ⟨α, ?_⟩
      have hsq : eG.symm.toMonoidHom.comp (glFrobDiagHom Fq N d) =
          diagonalTorusHom (frobeniusFixedSubfield Fq d) N :=
        MonoidHom.ext fun u ↦ eG.symm_apply_apply _
      dsimp only [α]
      rw [map_comp_id_trivial, map_congr_id_trivial hsq]
      have hβ := congrArg Subtype.val ((glTorusDetectionEquiv hr2 hdvd_d
        (isUnit_zmod_pow_of_coprime hm) N hNr k).apply_symm_apply ⟨ηd, hηd⟩)
      rwa [coe_glTorusDetectionEquiv_apply] at hβ
  choose mkAlpha hmkAlpha using hmkAlpha_ex
  have hcompat : ∀ {d₁ d₂ : ℕ+}
      (hle : glFrobeniusSubgroup Fq N d₁ ≤ glFrobeniusSubgroup Fq N d₂),
      groupCohomology.map (Subgroup.inclusion hle)
        (resTrivialHom (Subgroup.inclusion hle) (ZMod (r ^ m))) k (mkAlpha d₂) =
      mkAlpha d₁ := fun {d₁ d₂} hle ↦ by
    obtain ⟨hfin₁, hcard₁⟩ := frobeniusFixedSubfield_finite_card Fq d₁
    let := hfin₁
    have hdvd₁ : r ∣ Fintype.card (frobeniusFixedSubfield Fq d₁) - 1 := by
      rw [hcard₁]
      exact dvd_trans hdvd (Nat.sub_one_dvd_pow_sub_one (Fintype.card Fq) d₁.val)
    let eG₁ : GL (Fin N) (frobeniusFixedSubfield Fq d₁) ≃* glFrobeniusSubgroup Fq N d₁ :=
      MulEquiv.ofBijective (MonoidHom.rangeRestrict _)
        ⟨fun A B h ↦ Units.ext (Matrix.ext fun i j ↦ Subtype.ext (congrFun (congrFun
          (congrArg (fun X : GL (Fin N) Fbar ↦ (X : Matrix (Fin N) (Fin N) Fbar))
            (congrArg Subtype.val h)) i) j)),
         MonoidHom.rangeRestrict_surjective _⟩
    let isoG₁ := groupCohomology.mapIso
      (A := Rep.trivial (ZMod (r ^ m)) (glFrobeniusSubgroup Fq N d₁) (ZMod (r ^ m)))
      (B := Rep.trivial (ZMod (r ^ m)) (GL (Fin N) (frobeniusFixedSubfield Fq d₁)) (ZMod (r ^ m)))
      eG₁ (LinearEquiv.refl _ _) (fun _ ↦ rfl) k
    apply isoG₁.symm.toLinearEquiv.injective
    apply (glTorusDetectionEquiv hr2 hdvd₁ (isUnit_zmod_pow_of_coprime hm) N hNr k).injective
    apply Subtype.ext
    rw [coe_glTorusDetectionEquiv_apply, coe_glTorusDetectionEquiv_apply]
    change groupCohomology.map (diagonalTorusHom (frobeniusFixedSubfield Fq d₁) N)
        (𝟙 (Rep.trivial (ZMod (r ^ m)) (Fin N → (frobeniusFixedSubfield Fq d₁)ˣ) (ZMod (r ^ m))))
        k (isoG₁.inv _) =
      groupCohomology.map (diagonalTorusHom (frobeniusFixedSubfield Fq d₁) N)
        (𝟙 (Rep.trivial (ZMod (r ^ m)) (Fin N → (frobeniusFixedSubfield Fq d₁)ˣ) (ZMod (r ^ m))))
        k (isoG₁.inv _)
    rw [mapIso_inv_eq, mapIso_inv_eq, map_resTrivialHom_eq, map_comp_id_trivial,
      map_comp_id_trivial, map_comp_id_trivial]
    have hsub : frobeniusFixedSubfield Fq d₁ ≤ frobeniusFixedSubfield Fq d₂ := by
      intro x hx
      by_cases hx0 : x = 0
      · subst hx0
        exact zero_mem _
      · let u : Fin N → (frobeniusFixedSubfield Fq d₁)ˣ :=
          fun _ ↦ Units.mk0 ⟨x, hx⟩ (fun h ↦ hx0 (congrArg Subtype.val h))
        have hmem2 : GeneralLinearGroup.map (frobeniusFixedSubfield Fq d₁).subtype
            (diagonalTorusHom (frobeniusFixedSubfield Fq d₁) N u) ∈
            glFrobeniusSubgroup Fq N d₂ := hle ⟨diagonalTorusHom _ N u, rfl⟩
        obtain ⟨B, hB⟩ := hmem2
        rw [map_diagonalTorusHom] at hB
        have h00 := congrFun (congrFun (congrArg (fun X : GL (Fin N) Fbar ↦
          (X : Matrix (Fin N) (Fin N) Fbar)) hB) ⟨0, hNp⟩) ⟨0, hNp⟩
        rw [coe_diagonalTorusHom, Matrix.diagonal_apply_eq] at h00
        change ((B : Matrix (Fin N) (Fin N) (frobeniusFixedSubfield Fq d₂))
          ⟨0, hNp⟩ ⟨0, hNp⟩ : Fbar) = x at h00
        exact h00 ▸ ((B : Matrix (Fin N) (Fin N) (frobeniusFixedSubfield Fq d₂))
          ⟨0, hNp⟩ ⟨0, hNp⟩).2
    let inc : frobeniusFixedSubfield Fq d₁ →+* frobeniusFixedSubfield Fq d₂ :=
      Subfield.inclusion hsub
    have hsq : (Subgroup.inclusion hle).comp (eG₁.toMonoidHom.comp
        (diagonalTorusHom (frobeniusFixedSubfield Fq d₁) N)) =
        (glFrobDiagHom Fq N d₂).comp (mapTorusUnits inc N) :=
      MonoidHom.ext fun u ↦ Subtype.ext <| by
        change GeneralLinearGroup.map (frobeniusFixedSubfield Fq d₁).subtype
            (diagonalTorusHom (frobeniusFixedSubfield Fq d₁) N u) =
          GeneralLinearGroup.map (frobeniusFixedSubfield Fq d₂).subtype
            (diagonalTorusHom (frobeniusFixedSubfield Fq d₂) N (mapTorusUnits inc N u))
        rw [map_diagonalTorusHom, map_diagonalTorusHom]
        congr 1
    have hsqR : eG₁.toMonoidHom.comp (diagonalTorusHom (frobeniusFixedSubfield Fq d₁) N) =
        glFrobDiagHom Fq N d₁ := MonoidHom.ext fun _ ↦ Subtype.ext rfl
    have hsqT : (mapTorusUnits (frobeniusFixedSubfield Fq d₂).subtype N).comp
        (mapTorusUnits inc N) = mapTorusUnits (frobeniusFixedSubfield Fq d₁).subtype N :=
      MonoidHom.ext fun _ ↦ funext fun _ ↦ Units.ext rfl
    rw [map_congr_id_trivial hsq,
      ← map_comp_id_trivial (mapTorusUnits inc N) (glFrobDiagHom Fq N d₂),
      hmkAlpha d₂, map_comp_id_trivial, map_congr_id_trivial hsqT,
      map_congr_id_trivial hsqR]
    exact (hmkAlpha d₁).symm
  let α := eqGL.symm ⟨fun d ↦ mkAlpha d, @hcompat⟩
  refine ⟨α, Subtype.ext ?_⟩
  change groupCohomology.map (diagonalTorusHom Fbar N)
      (𝟙 (Rep.trivial (ZMod (r ^ m)) (Fin N → Fbarˣ) (ZMod (r ^ m)))) k α = η
  apply eqT.injective
  apply Subtype.ext
  funext d
  rw [directedUnionCohomologyEquiv_apply, directedUnionCohomologyEquiv_apply]
  let eT : (Fin N → (frobeniusFixedSubfield Fq d)ˣ) ≃* torusFrobeniusSubgroup Fq N d :=
    MulEquiv.ofBijective (MonoidHom.rangeRestrict _)
      ⟨fun u v h ↦ funext fun i ↦ Units.ext (Subtype.ext (congrArg Units.val
        (congrFun (congrArg Subtype.val h) i))), MonoidHom.rangeRestrict_surjective _⟩
  let isoT := groupCohomology.mapIso
    (A := Rep.trivial (ZMod (r ^ m)) (torusFrobeniusSubgroup Fq N d) (ZMod (r ^ m)))
    (B := Rep.trivial (ZMod (r ^ m)) (Fin N → (frobeniusFixedSubfield Fq d)ˣ) (ZMod (r ^ m)))
    eT (LinearEquiv.refl _ _) (fun _ ↦ rfl) k
  apply isoT.symm.toLinearEquiv.injective
  change isoT.inv _ = isoT.inv _
  rw [mapIso_inv_eq, mapIso_inv_eq, map_resTrivialHom_eq, map_resTrivialHom_eq,
    map_comp_id_trivial, map_comp_id_trivial, map_comp_id_trivial]
  have hLsq : (diagonalTorusHom Fbar N).comp
      ((torusFrobeniusSubgroup Fq N d).subtype.comp eT.toMonoidHom) =
      (glFrobeniusSubgroup Fq N d).subtype.comp (glFrobDiagHom Fq N d) :=
    MonoidHom.ext fun u ↦ by
      change diagonalTorusHom Fbar N
          (mapTorusUnits (frobeniusFixedSubfield Fq d).subtype N u) =
        GeneralLinearGroup.map (frobeniusFixedSubfield Fq d).subtype
          (diagonalTorusHom (frobeniusFixedSubfield Fq d) N u)
      exact (map_diagonalTorusHom (frobeniusFixedSubfield Fq d).subtype N u).symm
  have hRsq : (torusFrobeniusSubgroup Fq N d).subtype.comp eT.toMonoidHom =
      mapTorusUnits (frobeniusFixedSubfield Fq d).subtype N :=
    MonoidHom.ext fun _ ↦ funext fun _ ↦ Units.ext rfl
  have hαd : groupCohomology.map (glFrobeniusSubgroup Fq N d).subtype
      (𝟙 (Rep.trivial (ZMod (r ^ m)) (glFrobeniusSubgroup Fq N d) (ZMod (r ^ m)))) k α =
      mkAlpha d := by
    have h := congrFun (congrArg Subtype.val
      (eqGL.apply_symm_apply ⟨fun d ↦ mkAlpha d, @hcompat⟩)) d
    rw [directedUnionCohomologyEquiv_apply, map_resTrivialHom_eq] at h
    exact h
  rw [map_congr_id_trivial hLsq,
    ← map_comp_id_trivial (glFrobDiagHom Fq N d) (glFrobeniusSubgroup Fq N d).subtype,
    hαd, hmkAlpha d, map_congr_id_trivial hRsq]

/-- **Full Torus Detection for `GL_N(𝔽̄_q)`** (`r ≠ 2`, `1 ≤ m`, `r ∣ q - 1`, `N < r`):
restriction along `diagonalTorusHom (AlgebraicClosure Fq) N` induces a `ZMod (r^m)`-linear
isomorphism `H^k(GL_N(𝔽̄_q); ZMod (r^m)) ≃ₗ H^k(T_N(𝔽̄_q); ZMod (r^m))^{S_N}` in EVERY degree `k`
(`\label{thm:sct-srg-algclosed-detection}`). -/
def glAlgClosedTorusDetectionEquiv {r m : ℕ} [Fact r.Prime] (hr2 : r ≠ 2) (hm : 1 ≤ m)
    {Fq : Type} [Field Fq] [Fintype Fq] (hdvd : r ∣ Fintype.card Fq - 1)
    (N : ℕ) (hNr : N < r) (k : ℕ) :
    groupCohomology (Rep.trivial (ZMod (r ^ m)) (GL (Fin N) (AlgebraicClosure Fq))
      (ZMod (r ^ m))) k ≃ₗ[ZMod (r ^ m)]
      weylInvariantGroupCohomology (ZMod (r ^ m)) (AlgebraicClosure Fq) (ZMod (r ^ m)) N k :=
  LinearEquiv.ofBijective
    ((groupCohomology.map (diagonalTorusHom (AlgebraicClosure Fq) N)
        (A := Rep.trivial (ZMod (r ^ m)) (GL (Fin N) (AlgebraicClosure Fq)) (ZMod (r ^ m)))
        (B := Rep.trivial (ZMod (r ^ m)) (Fin N → (AlgebraicClosure Fq)ˣ) (ZMod (r ^ m)))
        (𝟙 (Rep.trivial (ZMod (r ^ m)) (Fin N → (AlgebraicClosure Fq)ˣ) (ZMod (r ^ m))))
        k).hom.codRestrict
      (weylInvariantGroupCohomology (ZMod (r ^ m)) (AlgebraicClosure Fq) (ZMod (r ^ m)) N k)
      (mem_weylInvariantGroupCohomology_of_res (ZMod (r ^ m)) (AlgebraicClosure Fq)
        (ZMod (r ^ m)) N k))
    ⟨glAlgClosedTorusDetection_injective hr2 hm hdvd N hNr k,
     glAlgClosedTorusDetection_surjective hr2 hm hdvd N hNr k⟩

private theorem coe_glAlgClosedTorusDetectionEquiv_apply {r m : ℕ} [Fact r.Prime] (hr2 : r ≠ 2)
    (hm : 1 ≤ m) {Fq : Type} [Field Fq] [Fintype Fq] (hdvd : r ∣ Fintype.card Fq - 1)
    (N : ℕ) (hNr : N < r) (k : ℕ)
    (x : groupCohomology (Rep.trivial (ZMod (r ^ m)) (GL (Fin N) (AlgebraicClosure Fq))
      (ZMod (r ^ m))) k) :
    (glAlgClosedTorusDetectionEquiv hr2 hm hdvd N hNr k x :
        groupCohomology (Rep.trivial (ZMod (r ^ m)) (Fin N → (AlgebraicClosure Fq)ˣ)
          (ZMod (r ^ m))) k) =
      groupCohomology.map (diagonalTorusHom (AlgebraicClosure Fq) N)
        (A := Rep.trivial (ZMod (r ^ m)) (GL (Fin N) (AlgebraicClosure Fq)) (ZMod (r ^ m)))
        (B := Rep.trivial (ZMod (r ^ m)) (Fin N → (AlgebraicClosure Fq)ˣ) (ZMod (r ^ m)))
        (𝟙 (Rep.trivial (ZMod (r ^ m)) (Fin N → (AlgebraicClosure Fq)ˣ) (ZMod (r ^ m)))) k x := by
  simp [glAlgClosedTorusDetectionEquiv]
  rfl

/-- **Odd Mod-`r^m` Cohomology Vanishing for `GL_N(𝔽̄_q)`** (`r ≠ 2`, `1 ≤ m`, `r ∣ q - 1`, `N < r`)
for every odd degree `k` (`\label{thm:sct-srg-algclosed-odd}`). -/
theorem subsingleton_glAlgClosed_odd {r m : ℕ} [Fact r.Prime] (hr2 : r ≠ 2) (hm : 1 ≤ m)
    {Fq : Type} [Field Fq] [Fintype Fq] (hdvd : r ∣ Fintype.card Fq - 1)
    (N k : ℕ) (hNr : N < r) (hk : Odd k) :
    Subsingleton (groupCohomology
      (Rep.trivial (ZMod (r ^ m)) (GL (Fin N) (AlgebraicClosure Fq)) (ZMod (r ^ m))) k) := by
  have hr : r.Prime := Fact.out
  obtain ⟨p, _, f, hp, hq_eq⟩ := FiniteField.card' Fq
  have : CharP (AlgebraicClosure Fq) p := charP_of_injective_algebraMap' Fq p
  have hrF : (r : AlgebraicClosure Fq) ≠ 0 := by
    rw [ne_eq, CharP.cast_eq_zero_iff (AlgebraicClosure Fq) p]
    intro hpr
    have hpeq : p = r := (Nat.prime_dvd_prime_iff_eq hp hr).mp hpr
    subst hpeq
    have hd1 : p ∣ Fintype.card Fq := by
      rw [hq_eq]
      exact dvd_pow_self p f.ne_zero
    have hq_pos : 1 ≤ Fintype.card Fq := Fintype.card_pos
    have hd2 : p ∣ 1 := by
      have hsub := Nat.dvd_sub hd1 hdvd
      rwa [Nat.sub_sub_self hq_pos] at hsub
    exact hp.not_dvd_one hd2
  have : Subsingleton (groupCohomology
      (Rep.trivial (ZMod (r ^ m)) (Fin N → (AlgebraicClosure Fq)ˣ) (ZMod (r ^ m))) k) :=
    subsingleton_torusAlgClosed_odd hm hrF N k hk
  let eqD := glAlgClosedTorusDetectionEquiv hr2 hm hdvd N hNr k
  exact (Subtype.val_injective.comp eqD.injective).subsingleton

/-- **Universal Mod-`r^m` Chern Classes on `GL_N(𝔽̄_q)`**
(`\label{def:sct-srg-algclosed-chern}`). -/
def glAlgClosedChernClass {r m : ℕ} [Fact r.Prime] (hr2 : r ≠ 2) (hm : 1 ≤ m)
    {Fq : Type} [Field Fq] [Fintype Fq] (hdvd : r ∣ Fintype.card Fq - 1)
    (hrF : (r : AlgebraicClosure Fq) ≠ 0)
    (ζ : (AlgebraicClosure Fq)ˣ) (hζ : orderOf ζ = r ^ m)
    (N : ℕ) (hNr : N < r) (i : ℕ) :
    groupCohomology
      (Rep.trivial (ZMod (r ^ m)) (GL (Fin N) (AlgebraicClosure Fq)) (ZMod (r ^ m))) (2 * i) :=
  (glAlgClosedTorusDetectionEquiv hr2 hm hdvd N hNr (2 * i)).symm
    ⟨torusChernClass (algClosedGenTwo hm hrF ζ hζ) N i, fun w ↦
      map_permTorusHom_torusChernClass (algClosedGenTwo hm hrF ζ hζ) N i w⟩

@[simp] theorem res_diagonalTorusHom_glAlgClosedChernClass {r m : ℕ} [Fact r.Prime] (hr2 : r ≠ 2)
    (hm : 1 ≤ m) {Fq : Type} [Field Fq] [Fintype Fq] (hdvd : r ∣ Fintype.card Fq - 1)
    (hrF : (r : AlgebraicClosure Fq) ≠ 0) (ζ : (AlgebraicClosure Fq)ˣ) (hζ : orderOf ζ = r ^ m)
    (N : ℕ) (hNr : N < r) (i : ℕ) :
    groupCohomology.map (diagonalTorusHom (AlgebraicClosure Fq) N)
        (𝟙 (Rep.trivial (ZMod (r ^ m)) (Fin N → (AlgebraicClosure Fq)ˣ) (ZMod (r ^ m)))) (2 * i)
        (glAlgClosedChernClass hr2 hm hdvd hrF ζ hζ N hNr i) =
      torusChernClass (algClosedGenTwo hm hrF ζ hζ) N i := by
  have h := congrArg Subtype.val
    ((glAlgClosedTorusDetectionEquiv hr2 hm hdvd N hNr (2 * i)).apply_symm_apply
      ⟨torusChernClass (algClosedGenTwo hm hrF ζ hζ) N i, fun w ↦
        map_permTorusHom_torusChernClass (algClosedGenTwo hm hrF ζ hζ) N i w⟩)
  rwa [coe_glAlgClosedTorusDetectionEquiv_apply] at h

/-- **Full Mod-`r^m` Cohomology Ring Isomorphism for `GL_N(𝔽̄_q)` (Suslin Rigidity Input)**:
`(ZMod (r^m))[c_1, …, c_N] ≃ₐ H^{2*}(GL_N(AlgebraicClosure Fq); ZMod (r^m))`
sending `X i ↦ glAlgClosedChernClass (i + 1)` (`\label{thm:sct-srg-algclosed-ring}`). -/
def glAlgClosedCohomEquiv {r m : ℕ} [Fact r.Prime] (hr2 : r ≠ 2) (hm : 1 ≤ m)
    {Fq : Type} [Field Fq] [Fintype Fq] (hdvd : r ∣ Fintype.card Fq - 1)
    (hrF : (r : AlgebraicClosure Fq) ≠ 0) (ζ : (AlgebraicClosure Fq)ˣ) (hζ : orderOf ζ = r ^ m)
    (N : ℕ) (hNr : N < r) :
    MvPolynomial (Fin N) (ZMod (r ^ m)) ≃ₐ[ZMod (r ^ m)]
      evenCohomologySubalgebra (ZMod (r ^ m)) (GL (Fin N) (AlgebraicClosure Fq)) :=
  AlgEquiv.ofBijective
    (MvPolynomial.aeval fun i : Fin N ↦
      evenOf (ZMod (r ^ m)) (GL (Fin N) (AlgebraicClosure Fq)) (i.val + 1)
        (glAlgClosedChernClass hr2 hm hdvd hrF ζ hζ N hNr (i.val + 1))) <| by
  let Fbar := AlgebraicClosure Fq
  let φ : MvPolynomial (Fin N) (ZMod (r ^ m)) →ₐ[ZMod (r ^ m)]
      evenCohomologySubalgebra (ZMod (r ^ m)) (GL (Fin N) Fbar) :=
    MvPolynomial.aeval fun i : Fin N ↦
      evenOf (ZMod (r ^ m)) (GL (Fin N) Fbar) (i.val + 1)
        (glAlgClosedChernClass hr2 hm hdvd hrF ζ hζ N hNr (i.val + 1))
  let resEven : evenCohomologySubalgebra (ZMod (r ^ m)) (GL (Fin N) Fbar) →ₐ[ZMod (r ^ m)]
      weylInvariantEvenSubalgebra (ZMod (r ^ m)) Fbarˣ N :=
    (evenCohomologyRingMap (ZMod (r ^ m)) (GL (Fin N) Fbar) (diagonalTorusHom Fbar N)).codRestrict
      (weylInvariantEvenSubalgebra (ZMod (r ^ m)) Fbarˣ N) fun x w ↦ by
        apply Subtype.ext
        ext j
        change (cohomologyRingMap (k := ZMod (r ^ m)) (permTorusHom Fbarˣ N w)
          (cohomologyRingMap (k := ZMod (r ^ m)) (diagonalTorusHom Fbar N) x.1)) j =
          (cohomologyRingMap (k := ZMod (r ^ m)) (diagonalTorusHom Fbar N) x.1) j
        rw [cohomologyRingMap_apply', cohomologyRingMap_apply',
          map_congr_id_trivial (permTorusHom_eq_torusWeylHom Fbar N w)]
        exact mem_weylInvariantGroupCohomology_of_res (ZMod (r ^ m)) Fbar (ZMod (r ^ m))
          N j (x.1 j) w
  have hres_bij : Function.Bijective resEven := by
    constructor
    · intro x y hxy
      apply Subtype.ext
      ext j
      have hj : groupCohomology.map (diagonalTorusHom Fbar N)
            (𝟙 (Rep.trivial (ZMod (r ^ m)) (Fin N → Fbarˣ) (ZMod (r ^ m)))) j (x.1 j) =
          groupCohomology.map (diagonalTorusHom Fbar N)
            (𝟙 (Rep.trivial (ZMod (r ^ m)) (Fin N → Fbarˣ) (ZMod (r ^ m)))) j (y.1 j) := by
        have h1 := congrArg (fun a : weylInvariantEvenSubalgebra (ZMod (r ^ m)) Fbarˣ N ↦
          a.1.1 j) hxy
        change (cohomologyRingMap (k := ZMod (r ^ m)) (diagonalTorusHom Fbar N) x.1) j =
          (cohomologyRingMap (k := ZMod (r ^ m)) (diagonalTorusHom Fbar N) y.1) j at h1
        rwa [cohomologyRingMap_apply', cohomologyRingMap_apply'] at h1
      exact (glAlgClosedTorusDetectionEquiv hr2 hm hdvd N hNr j).injective
        (Subtype.ext (by
          rw [coe_glAlgClosedTorusDetectionEquiv_apply,
            coe_glAlgClosedTorusDetectionEquiv_apply]
          exact hj))
    · intro ⟨y, hy⟩
      classical
      have hy_odd : ∀ j, Odd j → y.1 j = 0 := y.2
      have hterm : ∀ j : ℕ, ∃ α : groupCohomology (Rep.trivial (ZMod (r ^ m)) (GL (Fin N) Fbar)
            (ZMod (r ^ m))) j,
          groupCohomology.map (diagonalTorusHom Fbar N)
            (𝟙 (Rep.trivial (ZMod (r ^ m)) (Fin N → Fbarˣ) (ZMod (r ^ m)))) j α = y.1 j :=
          fun j ↦ by
        have hW : y.1 j ∈ weylInvariantGroupCohomology (ZMod (r ^ m)) Fbar (ZMod (r ^ m)) N j :=
          fun w ↦ by
            have hw := congrArg (fun a : evenCohomologySubalgebra (ZMod (r ^ m)) (Fin N → Fbarˣ) ↦
              a.1 j) (hy w)
            change (cohomologyRingMap (k := ZMod (r ^ m)) (permTorusHom Fbarˣ N w) y.1) j =
              y.1 j at hw
            rw [cohomologyRingMap_apply',
              map_congr_id_trivial (permTorusHom_eq_torusWeylHom Fbar N w)] at hw
            exact hw
        refine ⟨(glAlgClosedTorusDetectionEquiv hr2 hm hdvd N hNr j).symm ⟨y.1 j, hW⟩, by
          have h := congrArg Subtype.val
            ((glAlgClosedTorusDetectionEquiv hr2 hm hdvd N hNr j).apply_symm_apply ⟨y.1 j, hW⟩)
          rwa [coe_glAlgClosedTorusDetectionEquiv_apply] at h⟩
      choose α hα using hterm
      let x : evenCohomologySubalgebra (ZMod (r ^ m)) (GL (Fin N) Fbar) :=
        ⟨∑ j ∈ y.1.support, DirectSum.of _ j (α j), fun j hj ↦ by
          rw [directSum_finset_sum_apply']
          refine Finset.sum_eq_zero fun l hl ↦ ?_
          by_cases hlj : l = j
          · subst hlj
            exact absurd (hy_odd l hj) ((DFinsupp.mem_support_toFun _ _).mp hl)
          · exact DFinsupp.single_eq_of_ne (Ne.symm hlj)⟩
      refine ⟨x, Subtype.ext (Subtype.ext (by
        ext j
        change (cohomologyRingMap (k := ZMod (r ^ m)) (diagonalTorusHom Fbar N) x.1) j = y.1 j
        rw [cohomologyRingMap_apply']
        by_cases hj : j ∈ y.1.support
        · have hxj : x.1 j = α j := by
            change (∑ l ∈ y.1.support, DirectSum.of _ l (α l)) j = α j
            rw [directSum_finset_sum_apply', Finset.sum_eq_single j]
            · simp
            · intro l _ hne
              exact DFinsupp.single_eq_of_ne hne.symm
            · intro hm'
              exact absurd hj hm'
          rw [hxj, hα j]
        · have hxj : x.1 j = 0 := by
            change (∑ l ∈ y.1.support, DirectSum.of _ l (α l)) j = 0
            rw [directSum_finset_sum_apply']
            exact Finset.sum_eq_zero fun l hl ↦ DFinsupp.single_eq_of_ne (fun h ↦ hj (h ▸ hl))
          rw [hxj, map_zero]
          exact ((DFinsupp.notMem_support_iff).mp hj).symm))⟩
  have hcomp : resEven.comp φ = (torusAlgClosedWeylEquiv hm hrF ζ hζ N).toAlgHom := by
    apply MvPolynomial.algHom_ext
    intro i
    apply Subtype.ext
    change evenCohomologyRingMap (ZMod (r ^ m)) (GL (Fin N) Fbar) (diagonalTorusHom Fbar N)
        (φ (MvPolynomial.X i)) =
      (torusEsymmPolyHom (algClosedGenTwo hm hrF ζ hζ) N (MvPolynomial.X i)).1
    simp only [φ, MvPolynomial.aeval_X, evenCohomologyRingMap_evenOf]
    dsimp only [Fbar]
    rw [res_diagonalTorusHom_glAlgClosedChernClass]
    change evenOf (ZMod (r ^ m)) (Fin N → (AlgebraicClosure Fq)ˣ) (i.val + 1)
        (torusChernClass (algClosedGenTwo hm hrF ζ hζ) N (i.val + 1)) =
      torusEvenPolyHom (algClosedGenTwo hm hrF ζ hζ) N
        ((MvPolynomial.esymmAlgEquiv (Fin N) (ZMod (r ^ m)) (Fintype.card_fin N)
          (MvPolynomial.X i)).1)
    have hX := MvPolynomial.esymmAlgEquiv_symm_apply (σ := Fin N) (R := ZMod (r ^ m))
      (Fintype.card_fin N) i
    rw [← hX, AlgEquiv.apply_symm_apply, evenOf_torusChernClass]
  refine ⟨fun P Q hPQ ↦ (torusAlgClosedWeylEquiv hm hrF ζ hζ N).injective ?_, fun x ↦ ?_⟩
  · change (torusAlgClosedWeylEquiv hm hrF ζ hζ N).toAlgHom P =
      (torusAlgClosedWeylEquiv hm hrF ζ hζ N).toAlgHom Q
    rw [← hcomp, AlgHom.comp_apply, AlgHom.comp_apply, hPQ]
  · refine ⟨(torusAlgClosedWeylEquiv hm hrF ζ hζ N).symm (resEven x), hres_bij.1 ?_⟩
    rw [← AlgHom.comp_apply, hcomp]
    exact (torusAlgClosedWeylEquiv hm hrF ζ hζ N).apply_symm_apply (resEven x)

/-- **Galois Equivariance on `GL_N(𝔽̄_q)`**: any `σ : AlgebraicClosure Fq →+* AlgebraicClosure Fq`
with `σ(ζ) = ζ^c` acts on `glAlgClosedChernClass i` by `c^i`
(`\label{thm:sct-srg-algclosed-galois}`). -/
theorem map_glAlgClosedChernClass_pow {r m : ℕ} [Fact r.Prime] (hr2 : r ≠ 2) (hm : 1 ≤ m)
    {Fq : Type} [Field Fq] [Fintype Fq] (hdvd : r ∣ Fintype.card Fq - 1)
    (hrF : (r : AlgebraicClosure Fq) ≠ 0) (ζ : (AlgebraicClosure Fq)ˣ) (hζ : orderOf ζ = r ^ m)
    (σ : AlgebraicClosure Fq →+* AlgebraicClosure Fq) (c : ℕ)
    (hσ : Units.map σ.toMonoidHom ζ = ζ ^ c) (N : ℕ) (hNr : N < r) (i : ℕ) :
    groupCohomology.map (GeneralLinearGroup.map (n := Fin N) σ)
        (𝟙 (Rep.trivial (ZMod (r ^ m)) (GL (Fin N) (AlgebraicClosure Fq)) (ZMod (r ^ m)))) (2 * i)
        (glAlgClosedChernClass hr2 hm hdvd hrF ζ hζ N hNr i) =
      ((c : ZMod (r ^ m)) ^ i) • glAlgClosedChernClass hr2 hm hdvd hrF ζ hζ N hNr i := by
  apply (glAlgClosedTorusDetectionEquiv hr2 hm hdvd N hNr (2 * i)).injective
  apply Subtype.ext
  rw [map_smul, Submodule.coe_smul, coe_glAlgClosedTorusDetectionEquiv_apply,
    coe_glAlgClosedTorusDetectionEquiv_apply, res_diagonalTorusHom_glAlgClosedChernClass]
  have hsq : (GeneralLinearGroup.map (n := Fin N) σ).comp
        (diagonalTorusHom (AlgebraicClosure Fq) N) =
      (diagonalTorusHom (AlgebraicClosure Fq) N).comp
        (piMapMonoidHom fun _ : Fin N ↦ Units.map σ.toMonoidHom) :=
    (map_comp_diagonalTorusHom σ N).trans (congrArg _ (MonoidHom.ext fun _ ↦ rfl))
  rw [map_comp_id_trivial, map_congr_id_trivial hsq, ← map_comp_id_trivial,
    res_diagonalTorusHom_glAlgClosedChernClass]
  exact map_pi_torusChernClass_of_smul (algClosedGenTwo hm hrF ζ hζ) (Units.map σ.toMonoidHom)
    (c : ZMod (r ^ m))
    (by
      rw [← map_resTrivialSelf_eq]
      exact map_algClosedGenTwo_pow hm hrF ζ hζ (Units.map σ.toMonoidHom) c hσ) N i

/-- **Frobenius Equivariance on `GL_N(𝔽̄_q)`**: `Frob_q := FiniteField.frobeniusAlgEquivOfAlgebraic`
acts on `c_i` by `(Fintype.card Fq : ZMod (r^m)) ^ i` (`\label{thm:sct-srg-algclosed-galois}`). -/
theorem map_glAlgClosedChernClass_frobenius {r m : ℕ} [Fact r.Prime] (hr2 : r ≠ 2) (hm : 1 ≤ m)
    {Fq : Type} [Field Fq] [Fintype Fq] (hdvd : r ∣ Fintype.card Fq - 1)
    (hrF : (r : AlgebraicClosure Fq) ≠ 0) (ζ : (AlgebraicClosure Fq)ˣ) (hζ : orderOf ζ = r ^ m)
    (N : ℕ) (hNr : N < r) (i : ℕ) :
    groupCohomology.map
        (GeneralLinearGroup.map (n := Fin N)
          (FiniteField.frobeniusAlgEquivOfAlgebraic Fq (AlgebraicClosure Fq)).toRingHom)
        (𝟙 (Rep.trivial (ZMod (r ^ m)) (GL (Fin N) (AlgebraicClosure Fq)) (ZMod (r ^ m)))) (2 * i)
        (glAlgClosedChernClass hr2 hm hdvd hrF ζ hζ N hNr i) =
      ((Fintype.card Fq : ZMod (r ^ m)) ^ i) •
        glAlgClosedChernClass hr2 hm hdvd hrF ζ hζ N hNr i :=
  map_glAlgClosedChernClass_pow hr2 hm hdvd hrF ζ hζ _ (Fintype.card Fq)
    (Units.ext (by simp)) N hNr i

/-- **Modulus Coherence (`m₁ ≤ m₂`, e.g. `m + 1 → m`) on `GL_N(𝔽̄_q)`**
(`\label{thm:sct-srg-algclosed-galois}`). -/
theorem cohomologyCoeffMap_glAlgClosedChernClass {r m₁ m₂ : ℕ} [Fact r.Prime] (hr2 : r ≠ 2)
    (hm₁ : 1 ≤ m₁) (hm₁₂ : m₁ ≤ m₂) {Fq : Type} [Field Fq] [Fintype Fq]
    (hdvd : r ∣ Fintype.card Fq - 1) (hrF : (r : AlgebraicClosure Fq) ≠ 0)
    (ζ₂ : (AlgebraicClosure Fq)ˣ) (hζ₂ : orderOf ζ₂ = r ^ m₂)
    (ζ₁ : (AlgebraicClosure Fq)ˣ) (hζ₁ : orderOf ζ₁ = r ^ m₁)
    (hpow : ζ₁ = ζ₂ ^ (r ^ (m₂ - m₁))) (N : ℕ) (hNr : N < r) (i : ℕ) :
    cohomologyCoeffMap (ZMod.castHom (pow_dvd_pow r hm₁₂) (ZMod (r ^ m₁)))
        (GL (Fin N) (AlgebraicClosure Fq)) (2 * i)
        (glAlgClosedChernClass hr2 (le_trans hm₁ hm₁₂) hdvd hrF ζ₂ hζ₂ N hNr i) =
      glAlgClosedChernClass hr2 hm₁ hdvd hrF ζ₁ hζ₁ N hNr i := by
  apply (glAlgClosedTorusDetectionEquiv hr2 hm₁ hdvd N hNr (2 * i)).injective
  apply Subtype.ext
  rw [coe_glAlgClosedTorusDetectionEquiv_apply, coe_glAlgClosedTorusDetectionEquiv_apply,
    res_diagonalTorusHom_glAlgClosedChernClass, ← cohomologyCoeffMap_map,
    res_diagonalTorusHom_glAlgClosedChernClass]
  exact cohomologyCoeffMap_torusChernClass (ZMod.castHom (pow_dvd_pow r hm₁₂) (ZMod (r ^ m₁)))
    (algClosedGenTwo (le_trans hm₁ hm₁₂) hrF ζ₂ hζ₂) (algClosedGenTwo hm₁ hrF ζ₁ hζ₁)
    (cohomologyCoeffMap_algClosedGenTwo hm₁ hm₁₂ hrF ζ₂ hζ₂ ζ₁ hζ₁ hpow) N i

/-- **Stabilization on `GL_N(𝔽̄_q)`** (`N + 1 < r`) (`\label{thm:sct-srg-algclosed-galois}`). -/
theorem glAlgClosedChernClass_stabilizeGL {r m : ℕ} [Fact r.Prime] (hr2 : r ≠ 2) (hm : 1 ≤ m)
    {Fq : Type} [Field Fq] [Fintype Fq] (hdvd : r ∣ Fintype.card Fq - 1)
    (hrF : (r : AlgebraicClosure Fq) ≠ 0) (ζ : (AlgebraicClosure Fq)ˣ) (hζ : orderOf ζ = r ^ m)
    {N : ℕ} (hNr : N + 1 < r) (i : ℕ) :
    groupCohomology.map (stabilizeGLHom (AlgebraicClosure Fq) N)
        (𝟙 (Rep.trivial (ZMod (r ^ m)) (GL (Fin N) (AlgebraicClosure Fq)) (ZMod (r ^ m)))) (2 * i)
        (glAlgClosedChernClass hr2 hm hdvd hrF ζ hζ (N + 1) hNr i) =
      glAlgClosedChernClass hr2 hm hdvd hrF ζ hζ N (by omega) i := by
  apply (glAlgClosedTorusDetectionEquiv hr2 hm hdvd N (by omega) (2 * i)).injective
  apply Subtype.ext
  rw [coe_glAlgClosedTorusDetectionEquiv_apply, coe_glAlgClosedTorusDetectionEquiv_apply,
    res_diagonalTorusHom_glAlgClosedChernClass]
  have hsq : (stabilizeGLHom (AlgebraicClosure Fq) N).comp
        (diagonalTorusHom (AlgebraicClosure Fq) N) =
      (diagonalTorusHom (AlgebraicClosure Fq) (N + 1)).comp
        ((torusBlockSumHom (AlgebraicClosure Fq)ˣ N 1).comp
          (MonoidHom.inl (Fin N → (AlgebraicClosure Fq)ˣ) (Fin 1 → (AlgebraicClosure Fq)ˣ))) :=
    MonoidHom.ext fun u ↦ stabilizeGLHom_diagonalTorusHom (AlgebraicClosure Fq) N u
  rw [map_comp_id_trivial, map_congr_id_trivial hsq, ← map_comp_id_trivial,
    res_diagonalTorusHom_glAlgClosedChernClass]
  exact torusChernClass_stabilize (algClosedGenTwo hm hrF ζ hζ) N i

/-- **Universal Characteristic-`0` / General Algebraically Closed `F̄` (`(r : F̄) ≠ 0`) Bridge**:
for ANY algebraically closed field `F̄` with `(r : F̄) ≠ 0` (including `ℂ` and `ℚ̄`), the
determinant first Chern class `det^*(algClosedGenTwo ζ)` on `GL_N(F̄)` is Galois-equivariant and
coherent in `m₁ ≤ m₂`, while `T_N(F̄)` has vanishing odd cohomology and full Weyl-invariant ring
`(ZMod (r^m))[c_1, …, c_N]` (`\label{thm:sct-srg-char0-bridge}`). -/
@[expose] def glAlgClosedFirstChernClass {r m : ℕ} [Fact r.Prime] (hm : 1 ≤ m)
    {Fbar : Type} [Field Fbar] [IsAlgClosed Fbar] (hrF : (r : Fbar) ≠ 0)
    (ζ : Fbarˣ) (hζ : orderOf ζ = r ^ m) (N : ℕ) :
    groupCohomology (Rep.trivial (ZMod (r ^ m)) (GL (Fin N) Fbar) (ZMod (r ^ m))) 2 :=
  groupCohomology.map (GeneralLinearGroup.det : GL (Fin N) Fbar →* Fbarˣ)
    (𝟙 (Rep.trivial (ZMod (r ^ m)) (GL (Fin N) Fbar) (ZMod (r ^ m)))) 2
    (algClosedGenTwo hm hrF ζ hζ)

theorem map_glAlgClosedFirstChernClass_pow {r m : ℕ} [Fact r.Prime] (hm : 1 ≤ m)
    {Fbar : Type} [Field Fbar] [IsAlgClosed Fbar] (hrF : (r : Fbar) ≠ 0)
    (ζ : Fbarˣ) (hζ : orderOf ζ = r ^ m) (σ : Fbar →+* Fbar) (c : ℕ)
    (hσ : Units.map σ.toMonoidHom ζ = ζ ^ c) (N : ℕ) :
    groupCohomology.map (GeneralLinearGroup.map (n := Fin N) σ)
        (𝟙 (Rep.trivial (ZMod (r ^ m)) (GL (Fin N) Fbar) (ZMod (r ^ m)))) 2
        (glAlgClosedFirstChernClass hm hrF ζ hζ N) =
      (c : ZMod (r ^ m)) • glAlgClosedFirstChernClass hm hrF ζ hζ N := by
  have hsq : (GeneralLinearGroup.det : GL (Fin N) Fbar →* Fbarˣ).comp
      (GeneralLinearGroup.map (n := Fin N) σ) =
      (Units.map σ.toMonoidHom).comp (GeneralLinearGroup.det : GL (Fin N) Fbar →* Fbarˣ) :=
    MonoidHom.ext fun A ↦ Units.ext (by simp [GeneralLinearGroup.val_det_apply, RingHom.map_det])
  have hσ_gen : groupCohomology.map (Units.map σ.toMonoidHom)
        (𝟙 (Rep.trivial (ZMod (r ^ m)) Fbarˣ (ZMod (r ^ m)))) 2 (algClosedGenTwo hm hrF ζ hζ) =
      (c : ZMod (r ^ m)) • algClosedGenTwo hm hrF ζ hζ := by
    rw [← map_resTrivialSelf_eq]
    exact map_algClosedGenTwo_pow hm hrF ζ hζ (Units.map σ.toMonoidHom) c hσ
  dsimp only [glAlgClosedFirstChernClass]
  rw [map_comp_id_trivial, map_congr_id_trivial hsq, ← map_comp_id_trivial, hσ_gen, map_smul]

theorem cohomologyCoeffMap_glAlgClosedFirstChernClass {r m₁ m₂ : ℕ} [Fact r.Prime] (hm₁ : 1 ≤ m₁)
    (hm₁₂ : m₁ ≤ m₂) {Fbar : Type} [Field Fbar] [IsAlgClosed Fbar] (hrF : (r : Fbar) ≠ 0)
    (ζ₂ : Fbarˣ) (hζ₂ : orderOf ζ₂ = r ^ m₂) (ζ₁ : Fbarˣ) (hζ₁ : orderOf ζ₁ = r ^ m₁)
    (hpow : ζ₁ = ζ₂ ^ (r ^ (m₂ - m₁))) (N : ℕ) :
    cohomologyCoeffMap (ZMod.castHom (pow_dvd_pow r hm₁₂) (ZMod (r ^ m₁))) (GL (Fin N) Fbar) 2
        (glAlgClosedFirstChernClass (le_trans hm₁ hm₁₂) hrF ζ₂ hζ₂ N) =
      glAlgClosedFirstChernClass hm₁ hrF ζ₁ hζ₁ N := by
  rw [glAlgClosedFirstChernClass, glAlgClosedFirstChernClass, cohomologyCoeffMap_map,
    cohomologyCoeffMap_algClosedGenTwo hm₁ hm₁₂ hrF ζ₂ hζ₂ ζ₁ hζ₁ hpow]

end AlgClosedGlColimit

/-! ### 2. Concrete Non-Vacuous Ground Witnesses and Sharpness Counterexamples -/

section GroundWitnessesAndSharpness

/-- **Concrete Ground Witness 1 (`ZMod 7`, `r = 3`, `m = 1`, `N = 2`)**: the primitive 3rd root
`ζ = 2 ∈ (ZMod 7)ˣ` produces distinct non-zero universal Chern classes `c_1 ∈ H^2(GL_2(ZMod 7);
ZMod 3)` and `c_2 ∈ H^4(GL_2(ZMod 7); ZMod 3)` matching `AdamsOrder.adamsOrder 7 1 = 6`
(`\label{prop:sct-srg-witness}`). -/
theorem ground_witness_zmod7_gl2 :
    let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    let _ : Fact (Nat.Prime 7) := ⟨by norm_num⟩
    ∃ (ζ : (ZMod 7)ˣ) (hζ : orderOf ζ = 3 ^ 1),
      PaperLib.Algebra.KTheory.QuillenFiniteField.AdamsOrder.adamsOrder
      (Fintype.card (ZMod 7)) 1 = 6 ∧
      glChernClass (r := 3) (m := 1) (by omega) le_rfl ζ hζ 2 (by omega) 1 ≠ 0 ∧
      glChernClass (r := 3) (m := 1) (by omega) le_rfl ζ hζ 2 (by omega) 2 ≠ 0 := by
  have h2 : (2 : ZMod 7) ≠ 0 := fun h ↦ by
    have hv : (2 : ℕ) = 0 := congrArg ZMod.val h
    omega
  have h2_3 : (2 : ZMod 7) ^ 3 = 1 := rfl
  have h2_1 : (2 : ZMod 7) ^ 1 ≠ 1 := fun h ↦ by
    have hv : (2 : ℕ) = 1 := congrArg ZMod.val h
    omega
  have h2_2 : (2 : ZMod 7) ^ 2 ≠ 1 := fun h ↦ by
    have hv : (4 : ℕ) = 1 := congrArg ZMod.val h
    omega
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  let ζ : (ZMod 7)ˣ := Units.mk0 2 h2
  have hζ : orderOf ζ = 3 ^ 1 := by
    rw [pow_one, orderOf_eq_iff (by omega)]
    refine ⟨Units.ext h2_3, fun m hm hm0 heq ↦ ?_⟩
    have hv : (2 : ZMod 7) ^ m = 1 := congrArg Units.val heq
    interval_cases m
    · exact h2_1 hv
    · exact h2_2 hv
  refine ⟨ζ, hζ, rfl, ?_, ?_⟩
  · intro h0
    have hinj :=
      glEvenChernPolyHom_injective (r := 3) (m := 1) (by omega) le_rfl ζ hζ 2 (by omega)
    have hX : glEvenChernPolyHom (r := 3) (m := 1) (by omega) le_rfl ζ hζ 2 (by omega)
        (MvPolynomial.X 0) = 0 := by
      simp only [glEvenChernPolyHom_X, Fin.val_zero]
      exact Subtype.ext (by rw [coe_evenOf, h0, map_zero, Subalgebra.coe_zero])
    exact MvPolynomial.X_ne_zero (0 : Fin 2) (hinj (hX.trans (map_zero _).symm))
  · intro h0
    have hinj :=
      glEvenChernPolyHom_injective (r := 3) (m := 1) (by omega) le_rfl ζ hζ 2 (by omega)
    have hX : glEvenChernPolyHom (r := 3) (m := 1) (by omega) le_rfl ζ hζ 2 (by omega)
        (MvPolynomial.X 1) = 0 := by
      simp only [glEvenChernPolyHom_X, Fin.val_one]
      exact Subtype.ext (by rw [coe_evenOf, h0, map_zero, Subalgebra.coe_zero])
    exact MvPolynomial.X_ne_zero (1 : Fin 2) (hinj (hX.trans (map_zero _).symm))

/-- **Concrete Ground Witness 2 (`ZMod 11`, `r = 5`, `m = 1`, `N = 2`)**: the primitive 5th root
`ζ = 4 ∈ (ZMod 11)ˣ` yields nontrivial mod-`5` Chern classes `c_1, c_2` on `GL_2(ZMod 11)`
(`\label{prop:sct-srg-witness}`). -/
theorem ground_witness_zmod11_gl2 :
    let _ : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
    let _ : Fact (Nat.Prime 11) := ⟨by norm_num⟩
    ∃ (ζ : (ZMod 11)ˣ) (hζ : orderOf ζ = 5 ^ 1),
      glChernClass (r := 5) (m := 1) (by omega) le_rfl ζ hζ 2 (by omega) 1 ≠ 0 ∧
      glChernClass (r := 5) (m := 1) (by omega) le_rfl ζ hζ 2 (by omega) 2 ≠ 0 := by
  have h4 : (4 : ZMod 11) ≠ 0 := fun h ↦ by
    have hv : (4 : ℕ) = 0 := congrArg ZMod.val h
    omega
  have h4_5 : (4 : ZMod 11) ^ 5 = 1 := rfl
  have h4_1 : (4 : ZMod 11) ^ 1 ≠ 1 := fun h ↦ by
    have hv : (4 : ℕ) = 1 := congrArg ZMod.val h
    omega
  have h4_2 : (4 : ZMod 11) ^ 2 ≠ 1 := fun h ↦ by
    have hv : (5 : ℕ) = 1 := congrArg ZMod.val h
    omega
  have h4_3 : (4 : ZMod 11) ^ 3 ≠ 1 := fun h ↦ by
    have hv : (9 : ℕ) = 1 := congrArg ZMod.val h
    omega
  have h4_4 : (4 : ZMod 11) ^ 4 ≠ 1 := fun h ↦ by
    have hv : (3 : ℕ) = 1 := congrArg ZMod.val h
    omega
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  have : Fact (Nat.Prime 11) := ⟨by norm_num⟩
  let ζ : (ZMod 11)ˣ := Units.mk0 4 h4
  have hζ : orderOf ζ = 5 ^ 1 := by
    rw [pow_one, orderOf_eq_iff (by omega)]
    refine ⟨Units.ext h4_5, fun m hm hm0 heq ↦ ?_⟩
    have hv : (4 : ZMod 11) ^ m = 1 := congrArg Units.val heq
    interval_cases m
    · exact h4_1 hv
    · exact h4_2 hv
    · exact h4_3 hv
    · exact h4_4 hv
  refine ⟨ζ, hζ, ?_, ?_⟩
  · intro h0
    have hinj :=
      glEvenChernPolyHom_injective (r := 5) (m := 1) (by omega) le_rfl ζ hζ 2 (by omega)
    have hX : glEvenChernPolyHom (r := 5) (m := 1) (by omega) le_rfl ζ hζ 2 (by omega)
        (MvPolynomial.X 0) = 0 := by
      simp only [glEvenChernPolyHom_X, Fin.val_zero]
      exact Subtype.ext (by rw [coe_evenOf, h0, map_zero, Subalgebra.coe_zero])
    exact MvPolynomial.X_ne_zero (0 : Fin 2) (hinj (hX.trans (map_zero _).symm))
  · intro h0
    have hinj :=
      glEvenChernPolyHom_injective (r := 5) (m := 1) (by omega) le_rfl ζ hζ 2 (by omega)
    have hX : glEvenChernPolyHom (r := 5) (m := 1) (by omega) le_rfl ζ hζ 2 (by omega)
        (MvPolynomial.X 1) = 0 := by
      simp only [glEvenChernPolyHom_X, Fin.val_one]
      exact Subtype.ext (by rw [coe_evenOf, h0, map_zero, Subalgebra.coe_zero])
    exact MvPolynomial.X_ne_zero (1 : Fin 2) (hinj (hX.trans (map_zero _).symm))

/-- **Sharpness 1 (`r ≠ 2` is essential)**: for `r = 2` and `q = 3`, Lifting the Exponent fails:
`v_2(3^2 - 1) = 3 ≠ 2 = v_2(3 - 1) + v_2(2)` (`\label{prop:sct-srg-sharpness}`). -/
theorem sharpness_even_prime_lte_failure :
    multiplicity 2 (3 ^ 2 - 1) ≠ multiplicity 2 (3 - 1) + multiplicity 2 2 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h8 : multiplicity 2 (3 ^ 2 - 1) = 3 := by
    rw [show (3 ^ 2 - 1 : ℕ) = 2 ^ 3 from rfl]
    exact Nat.multiplicity_prime_pow (p := 2) 3
  have h2 : multiplicity 2 (3 - 1) = 1 := by
    rw [show (3 - 1 : ℕ) = 2 ^ 1 from rfl]
    exact Nat.multiplicity_prime_pow (p := 2) 1
  have h2' : multiplicity 2 2 = 1 := by
    rw [show (2 : ℕ) = 2 ^ 1 from rfl]
    exact Nat.multiplicity_prime_pow (p := 2) 1
  omega

/-- **Sharpness 2 (nontrivial torus hypothesis is essential)**: over `ZMod 2`, `(ZMod 2)ˣ` is
trivial, so `diagonalSubgroup (ZMod 2) 2 ⊤ = ⊥` has normalizer `⊤ ≠ monomialSubgroup (ZMod 2) 2`
(`\label{prop:sct-srg-sharpness}`). -/
theorem sharpness_zmod2_normalizer_failure :
    Subgroup.normalizer (diagonalSubgroup (ZMod 2) 2 ⊤ : Set (GL (Fin 2) (ZMod 2))) ≠
      monomialSubgroup (ZMod 2) 2 := by
  have hM2 : (Matrix.of ![![1, 1], ![0, 1]] : Matrix (Fin 2) (Fin 2) (ZMod 2)) *
      Matrix.of ![![1, 1], ![0, 1]] = 1 := by
    ext i j
    fin_cases i
    · fin_cases j
      · rfl
      · rfl
    · fin_cases j
      · rfl
      · rfl
  have hM3 : (Matrix.of ![![0, 1], ![1, 0]] : Matrix (Fin 2) (Fin 2) (ZMod 2)) *
      Matrix.of ![![0, 1], ![1, 0]] = 1 := by
    ext i j
    fin_cases i
    · fin_cases j
      · rfl
      · rfl
    · fin_cases j
      · rfl
      · rfl
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  intro heq
  have hnorm_top :
      Subgroup.normalizer (diagonalSubgroup (ZMod 2) 2 ⊤ : Set (GL (Fin 2) (ZMod 2))) = ⊤ := by
    rw [eq_top_iff]
    intro g _ d
    constructor
    · intro hd
      obtain ⟨u, rfl⟩ := mem_diagonalSubgroup_iff.mp hd
      have hu : (fun i ↦ (u i : (ZMod 2)ˣ)) = 1 :=
        funext fun i ↦ Subsingleton.elim (u i : (ZMod 2)ˣ) 1
      rw [hu, map_one, mul_one, mul_inv_cancel]
      exact one_mem _
    · intro hd
      obtain ⟨u, hu⟩ := mem_diagonalSubgroup_iff.mp hd
      have hu1 : (fun i ↦ (u i : (ZMod 2)ˣ)) = 1 :=
        funext fun i ↦ Subsingleton.elim (u i : (ZMod 2)ˣ) 1
      rw [hu1, map_one] at hu
      have hd1 : d = 1 := by
        calc d = g⁻¹ * (g * d * g⁻¹) * g := by group
          _ = g⁻¹ * 1 * g := by rw [← hu]
          _ = 1 := by group
      subst hd1
      exact one_mem _
  have hmon_top : monomialSubgroup (ZMod 2) 2 = ⊤ := heq.symm.trans hnorm_top
  have hcard2 : Nat.card (GL (Fin 2) (ZMod 2)) = 2 := by
    have h1 := natCard_monomialSubgroup (ZMod 2) 2
    rw [hmon_top] at h1
    have htop : Nat.card (⊤ : Subgroup (GL (Fin 2) (ZMod 2))) =
        Nat.card (GL (Fin 2) (ZMod 2)) :=
      Nat.card_congr Subgroup.topEquiv.toEquiv
    rw [htop] at h1
    simpa using h1
  let s1 : GL (Fin 2) (ZMod 2) := 1
  let s2 : GL (Fin 2) (ZMod 2) := Units.mk (Matrix.of ![![1, 1], ![0, 1]])
    (Matrix.of ![![1, 1], ![0, 1]]) hM2 hM2
  let s3 : GL (Fin 2) (ZMod 2) := Units.mk (Matrix.of ![![0, 1], ![1, 0]])
    (Matrix.of ![![0, 1], ![1, 0]]) hM3 hM3
  have h12 : s1 ≠ s2 := fun h ↦ by
    have h01 := congrFun (congrFun
      (congrArg (fun X : GL (Fin 2) (ZMod 2) ↦ (X : Matrix (Fin 2) (Fin 2) (ZMod 2))) h) 0) 1
    simp [s1, s2] at h01
  have h13 : s1 ≠ s3 := fun h ↦ by
    have h00 := congrFun (congrFun
      (congrArg (fun X : GL (Fin 2) (ZMod 2) ↦ (X : Matrix (Fin 2) (Fin 2) (ZMod 2))) h) 0) 0
    simp [s1, s3] at h00
  have h23 : s2 ≠ s3 := fun h ↦ by
    have h00 := congrFun (congrFun
      (congrArg (fun X : GL (Fin 2) (ZMod 2) ↦ (X : Matrix (Fin 2) (Fin 2) (ZMod 2))) h) 0) 0
    simp [s2, s3] at h00
  have hle : 3 ≤ Fintype.card (GL (Fin 2) (ZMod 2)) := by
    have hcard_fin : ({s1, s2, s3} : Finset (GL (Fin 2) (ZMod 2))).card = 3 := by
      simp [h12, h13, h23]
    rw [← hcard_fin]
    exact Finset.card_le_univ _
  rw [Nat.card_eq_fintype_card] at hcard2
  omega

/-- **Sharpness 3 (`r ∣ q - 1` is essential)**: for `Fq = ZMod 5` and `r = 3`, `3 ∤ 4 = |Fqˣ|`,
so `H^2((ZMod 5)ˣ; ZMod 3)` vanishes (`\label{prop:sct-srg-sharpness}`). -/
theorem sharpness_coprime_unit_group_cohomology_vanishes :
    Subsingleton (groupCohomology (Rep.trivial (ZMod 3) (ZMod 5)ˣ (ZMod 3)) 2) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  have h4 : ∀ u : (ZMod 5)ˣ, u ^ 4 = 1 := fun u ↦ by
    have h := pow_card_eq_one (x := u)
    rwa [ZMod.card_units 5] at h
  have hbij : Function.Bijective (fun u : (ZMod 5)ˣ ↦ u ^ 3) :=
    Finite.injective_iff_bijective.mp fun a b hab ↦ by
      calc a = (a ^ 4) ^ 2 * a := by rw [h4 a, one_pow, one_mul]
        _ = (a ^ 3) ^ 3 := by group
        _ = (b ^ 3) ^ 3 := by rw [hab]
        _ = (b ^ 4) ^ 2 * b := by group
        _ = b := by rw [h4 b, one_pow, one_mul]
  exact subsingleton_groupCohomology_zmod_pow_of_bijective_pow 3 1 le_rfl hbij 1

end GroundWitnessesAndSharpness

end PaperLib.NumberTheory.Iwasawa.SouleChernTower.SuslinGlCohom
