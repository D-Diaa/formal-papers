module

public import PaperLib.Combinatorics.Additive.CapSet
public import PaperLib.Combinatorics.Additive.CapSetExact.Defs
public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Combinatorics.Additive.AP.Three.Behrend
public import Mathlib.Combinatorics.Additive.Energy

import PaperLib.Combinatorics.Additive.BalogSzemerediGowers
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.Algebra.Module.Pi
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Combinatorics.Additive.AP.Three.Defs
import Mathlib.Combinatorics.Additive.FreimanHom
import Mathlib.Combinatorics.Additive.PluenneckeRuzsa
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Balog–Szemerédi–Gowers, Ruzsa Bounded-Torsion Model, Roth–Meshulam, and Behrend

This module develops four central pillars of additive combinatorics under standard Lean axioms:

1. **Gowers's Polynomial-Exponent Balog–Szemerédi–Gowers Theorem**:
   `additiveEnergy_ge_card_pow_four_div_doubling`,
   `gowers_balogSzemeredi_additiveEnergy`, `gowers_balogSzemeredi_selfDoubling`, and
   `gowers_balogSzemeredi_asymmetric_additiveEnergy`.
2. **Ruzsa's Bounded-Torsion Freiman Modeling Lemma**:
   `ruzsa_freimanModel_boundedTorsion` and `ruzsa_freimanModel_boundedTorsion_doubling`.
3. **Roth–Meshulam Fourier Density-Increment Cap Set Bound and Ellenberg–Gijswijt Bound**:
   `f3Fourier`, `f3Fourier_orthogonality`, `f3Fourier_parseval`,
   `f3Fourier_cubeSum_of_threeAPFree`, `f3Fourier_exists_ne_zero_norm_ge`,
   `f3Fourier_norm_le_three_mul_max_slice`, `f3CapSet_densityIncrement`,
   `meshulam_f3nCapSet_fourierDensityBound`, `crootLevPach_ellenbergGijswijt_capSet_expBound`,
   and `ellenbergGijswijt_base_lt`.
4. **Behrend's Spherical-Shell `3`-AP-Free Construction**:
   `behrend_explicitShell_threeAPFree` and `behrend_sphereConstruction_threeAPFree`.
5. **Non-Vacuity and Sharpness Witnesses**:
   `bsg_arithProg_vs_sidon_witness`, `ruzsa_boundedTorsion_finThree_witness`,
   `capSet_unitSquare_vs_line_witness`, and `behrend_shell_sixteen_witness`.
-/

public section

open Finset
open scoped BigOperators Combinatorics.Additive Pointwise

namespace Dynamics.LivsicOseledetsBSG

/-! ### 1. Gowers's Polynomial-Exponent Balog–Szemerédi–Gowers Theorem -/

section BalogSzemerediGowers

/-- Cauchy–Schwarz lower bound on additive energy in terms of doubling:
`#A ^ 4 / #(A + A) ≤ E[A]`. -/
theorem additiveEnergy_ge_card_pow_four_div_doubling
    {G : Type*} [AddCommGroup G] [DecidableEq G] (A : Finset G) :
    (#A : ℝ) ^ 4 / (#(A + A) : ℝ) ≤ (Finset.addEnergy A A : ℝ) := by
  rcases A.eq_empty_or_nonempty with rfl | hA
  · simp
  have hsum_pos : (0 : ℝ) < (#(A + A) : ℝ) := Nat.cast_pos.mpr (hA.add hA).card_pos
  rw [div_le_iff₀ hsum_pos]
  have hnat : #A ^ 2 * #A ^ 2 ≤ #(A + A) * E[A] := Finset.le_card_add_mul_addEnergy A A
  have hreal : ((#A : ℝ) ^ 2 * (#A : ℝ) ^ 2) ≤ (#(A + A) : ℝ) * (E[A] : ℝ) := by
    exact_mod_cast hnat
  linarith

/-- **Gowers's polynomial-exponent Balog–Szemerédi–Gowers theorem** in additive commutative groups:
if nonempty finite `A ⊆ G` satisfies `E[A] ≥ #A ^ 3 / K` with `K > 0`, then there exists nonempty
`A' ⊆ A` with `#A' ≥ #A / (8 * K)`, `#(A' - A') ≤ 2 ^ 19 * K ^ 9 * #A`, and
`#(A' + A') ≤ 2 ^ 41 * K ^ 19 * #A`. -/
theorem gowers_balogSzemeredi_additiveEnergy
    {G : Type*} [AddCommGroup G] [DecidableEq G]
    {A : Finset G} (hA : A.Nonempty) {K : ℝ} (hK : 0 < K)
    (hE : (#A : ℝ) ^ 3 / K ≤ (Finset.addEnergy A A : ℝ)) :
    ∃ A' ⊆ A,
      A'.Nonempty ∧
      (#A : ℝ) / (8 * K) ≤ (#A' : ℝ) ∧
      (#(A' - A') : ℝ) ≤ 2 ^ 19 * K ^ 9 * (#A : ℝ) ∧
      (#(A' + A') : ℝ) ≤ 2 ^ 41 * K ^ 19 * (#A : ℝ) := by
  have hc : 0 < (1 : ℝ) / K := one_div_pos.mpr hK
  have hE' : (1 / K) * (#A : ℝ) ^ 3 ≤ (E[A] : ℝ) := by
    simpa [one_div, div_eq_mul_inv, mul_comm] using hE
  obtain ⟨A', hA'A, hA'ne, hcard, hsub, hadd⟩ :=
    Finset.balog_szemeredi_gowers_self_add hA hc hE'
  refine ⟨A', hA'A, hA'ne, ?_, ?_, ?_⟩
  · simpa [div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using hcard
  · simpa [div_eq_mul_inv, one_div, inv_pow, inv_inv, mul_assoc] using hsub
  · simpa [div_eq_mul_inv, one_div, inv_pow, inv_inv, mul_assoc] using hadd

/-- **Self-normalized Balog–Szemerédi–Gowers doubling bound**: under `E[A] ≥ #A ^ 3 / K`, the
extracted dense subset `A' ⊆ A` satisfies `#(A' - A') ≤ 2 ^ 22 * K ^ 10 * #A'` and
`#(A' + A') ≤ 2 ^ 44 * K ^ 20 * #A'`. -/
theorem gowers_balogSzemeredi_selfDoubling
    {G : Type*} [AddCommGroup G] [DecidableEq G]
    {A : Finset G} (hA : A.Nonempty) {K : ℝ} (hK : 0 < K)
    (hE : (#A : ℝ) ^ 3 / K ≤ (Finset.addEnergy A A : ℝ)) :
    ∃ A' ⊆ A,
      A'.Nonempty ∧
      (#A : ℝ) / (8 * K) ≤ (#A' : ℝ) ∧
      (#(A' - A') : ℝ) ≤ 2 ^ 22 * K ^ 10 * (#A' : ℝ) ∧
      (#(A' + A') : ℝ) ≤ 2 ^ 44 * K ^ 20 * (#A' : ℝ) := by
  obtain ⟨A', hA'A, hA'ne, hcard, hsub, hadd⟩ :=
    gowers_balogSzemeredi_additiveEnergy hA hK hE
  have hA_le : (#A : ℝ) ≤ 8 * K * (#A' : ℝ) := by
    rw [div_le_iff₀ (by positivity)] at hcard
    nlinarith
  refine ⟨A', hA'A, hA'ne, hcard, ?_, ?_⟩
  · calc (#(A' - A') : ℝ) ≤ 2 ^ 19 * K ^ 9 * (#A : ℝ) := hsub
      _ ≤ 2 ^ 19 * K ^ 9 * (8 * K * (#A' : ℝ)) := by gcongr
      _ = 2 ^ 22 * K ^ 10 * (#A' : ℝ) := by ring
  · calc (#(A' + A') : ℝ) ≤ 2 ^ 41 * K ^ 19 * (#A : ℝ) := hadd
      _ ≤ 2 ^ 41 * K ^ 19 * (8 * K * (#A' : ℝ)) := by gcongr
      _ = 2 ^ 44 * K ^ 20 * (#A' : ℝ) := by ring

/-- **Asymmetric two-set Balog–Szemerédi–Gowers theorem**: if nonempty finite `A, B ⊆ G` satisfy
`E[A, B] ^ 2 ≥ #A ^ 3 * #B ^ 3 / K ^ 2` with `K > 0`, then there exists nonempty `A' ⊆ A` with
`#A' ≥ #A / (8 * K)`, `#(A' - A') ≤ 2 ^ 19 * K ^ 9 * #A`, and
`#(A' + A') ≤ 2 ^ 41 * K ^ 19 * #A`. -/
theorem gowers_balogSzemeredi_asymmetric_additiveEnergy
    {G : Type*} [AddCommGroup G] [DecidableEq G]
    {A B : Finset G} (hA : A.Nonempty) (hB : B.Nonempty) {K : ℝ} (hK : 0 < K)
    (hE : (#A : ℝ) ^ 3 * (#B : ℝ) ^ 3 / K ^ 2 ≤ (Finset.addEnergy A B : ℝ) ^ 2) :
    ∃ A' ⊆ A,
      A'.Nonempty ∧
      (#A : ℝ) / (8 * K) ≤ (#A' : ℝ) ∧
      (#(A' - A') : ℝ) ≤ 2 ^ 19 * K ^ 9 * (#A : ℝ) ∧
      (#(A' + A') : ℝ) ≤ 2 ^ 41 * K ^ 19 * (#A : ℝ) := by
  have hc : 0 < (1 : ℝ) / K := one_div_pos.mpr hK
  have hE' : (1 / K) ^ 2 * (#A : ℝ) ^ 3 * (#B : ℝ) ^ 3 ≤ (E[A, B] : ℝ) ^ 2 := by
    calc (1 / K) ^ 2 * (#A : ℝ) ^ 3 * (#B : ℝ) ^ 3
        = (#A : ℝ) ^ 3 * (#B : ℝ) ^ 3 / K ^ 2 := by ring
      _ ≤ (E[A, B] : ℝ) ^ 2 := hE
  obtain ⟨A', hA'A, hA'ne, hcard, hsub, hadd⟩ :=
    Finset.balog_szemeredi_gowers_sub_and_add hA hB hc hE'
  refine ⟨A', hA'A, hA'ne, ?_, ?_, ?_⟩
  · simpa [div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using hcard
  · simpa [div_eq_mul_inv, one_div, inv_pow, inv_inv, mul_assoc] using hsub
  · simpa [div_eq_mul_inv, one_div, inv_pow, inv_inv, mul_assoc] using hadd

end BalogSzemerediGowers

/-! ### 2. Ruzsa's Bounded-Torsion Freiman Modeling Lemma -/

section RuzsaBoundedTorsion

private lemma mem_span_of_mem_nsmul {p : ℕ} [Fact p.Prime] {V : Type*}
    [AddCommGroup V] [Module (ZMod p) V] [DecidableEq V] {A : Finset V} :
    ∀ {k : ℕ} {x : V}, x ∈ k • A → x ∈ Submodule.span (ZMod p) (A : Set V)
  | 0, x, hx => by
    rw [zero_nsmul, Finset.mem_zero] at hx
    subst hx
    exact Submodule.zero_mem _
  | k + 1, x, hx => by
    rw [succ_nsmul, Finset.mem_add] at hx
    rcases hx with ⟨y, hy, a, ha, rfl⟩
    exact Submodule.add_mem _ (mem_span_of_mem_nsmul hy) (Submodule.subset_span ha)

private lemma multiset_sum_mem_nsmul {G : Type*} [AddCommMonoid G] [DecidableEq G]
    {A : Finset G} (m : Multiset G) (hm : ∀ x ∈ m, x ∈ A) :
    m.sum ∈ (Multiset.card m) • A := by
  induction m using Multiset.induction_on with
  | empty => simp [Finset.mem_zero]
  | cons a m ih =>
    have ha : a ∈ A := hm a (Multiset.mem_cons_self a m)
    have hm' : ∀ x ∈ m, x ∈ A := fun x hx ↦ hm x (Multiset.mem_cons_of_mem hx)
    rw [Multiset.card_cons, succ_nsmul, Multiset.sum_cons, add_comm a m.sum]
    exact Finset.add_mem_add (ih hm') ha

private lemma nsmul_mem_nsmul {G : Type*} [AddCommMonoid G] [DecidableEq G]
    {A : Finset G} {a : G} (ha : a ∈ A) : ∀ k : ℕ, k • a ∈ k • A
  | 0 => by simp
  | k + 1 => by
    rw [succ_nsmul, succ_nsmul]
    exact Finset.add_mem_add (nsmul_mem_nsmul ha k) ha

private lemma finite_span_of_finset {p : ℕ} [Fact p.Prime] {V : Type*}
    [AddCommGroup V] [Module (ZMod p) V] (A : Finset V) :
    Finite (Submodule.span (ZMod p) (A : Set V)) := by
  classical
  let W := Submodule.span (ZMod p) (A : Set V)
  have : FiniteDimensional (ZMod p) W := FiniteDimensional.span_of_finite (ZMod p) A.finite_toSet
  let b := Module.Basis.ofVectorSpace (ZMod p) W
  let _ : Fintype (Module.Basis.ofVectorSpaceIndex (ZMod p) W) := inferInstance
  exact Finite.of_injective b.equivFun b.equivFun.injective

private lemma card_linearMap_eval_zero_mul {p m : ℕ} [Fact p.Prime] {W : Type*}
    [AddCommGroup W] [Module (ZMod p) W]
    [Fintype (W →ₗ[ZMod p] (Fin m → ZMod p))] (x : W) (hx : x ≠ 0) :
    (Finset.univ.filter fun ψ : W →ₗ[ZMod p] (Fin m → ZMod p) ↦ ψ x = 0).card * p ^ m =
      Fintype.card (W →ₗ[ZMod p] (Fin m → ZMod p)) := by
  classical
  let H := W →ₗ[ZMod p] (Fin m → ZMod p)
  have hsurj : Function.Surjective (fun ψ : H ↦ ψ x) := fun y ↦ by
    have hxbot : x ∉ (⊥ : Submodule (ZMod p) W) := by simpa using hx
    obtain ⟨ψ, _, hψx⟩ := LinearMap.exists_extend_of_notMem
      (0 : (⊥ : Submodule (ZMod p) W) →ₗ[ZMod p] (Fin m → ZMod p)) hxbot y
    exact ⟨ψ, hψx⟩
  choose sec hsec using hsurj
  let B := Finset.univ.filter fun ψ : H ↦ ψ x = 0
  let e : H ≃ B × (Fin m → ZMod p) :=
    { toFun := fun ψ ↦ (⟨ψ - sec (ψ x), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [LinearMap.sub_apply]
        dsimp only at hsec
        rw [hsec, sub_self]⟩⟩, ψ x)
      invFun := fun p ↦ p.1.1 + sec p.2
      left_inv := fun ψ ↦ by simp
      right_inv := fun ⟨⟨φ, hφ⟩, y⟩ ↦ by
        have hφ0 : φ x = 0 := (Finset.mem_filter.mp hφ).2
        have hsum : (φ + sec y) x = y := by
          rw [LinearMap.add_apply, hφ0]
          dsimp only at hsec
          rw [hsec, zero_add]
        exact Prod.ext (Subtype.ext (by simp [hsum])) hsum }
  have hcard : Fintype.card H = B.card * p ^ m := by
    calc Fintype.card H = Fintype.card (B × (Fin m → ZMod p)) := Fintype.card_congr e
      _ = Fintype.card B * Fintype.card (Fin m → ZMod p) := Fintype.card_prod _ _
      _ = B.card * p ^ m := by simp [Fintype.card_coe, ZMod.card]
  exact hcard.symm

/-- **Ruzsa's bounded-torsion Freiman modeling lemma**: for any prime `p`, `ZMod p`-vector space
`V`, finite `A ⊆ V`, integer `s ≥ 1`, and `m : ℕ` with `#(s • A - s • A) ≤ p ^ m`, there exists a
`ZMod p`-linear map `φ : V →ₗ[ZMod p] (Fin m → ZMod p)` inducing an additive Freiman
`s`-isomorphism from `A` onto `A.image φ`. -/
theorem ruzsa_freimanModel_boundedTorsion
    {p : ℕ} [Fact p.Prime]
    {V : Type*} [AddCommGroup V] [Module (ZMod p) V] [DecidableEq V]
    {A : Finset V} {s m : ℕ} (hs : 1 ≤ s) (hm : #(s • A - s • A) ≤ p ^ m) :
    ∃ φ : V →ₗ[ZMod p] (Fin m → ZMod p),
      IsAddFreimanIso s (A : Set V) ((A.image φ) : Set (Fin m → ZMod p)) φ := by
  classical
  rcases A.eq_empty_or_nonempty with rfl | hA
  · exact ⟨0, by simp [isAddFreimanIso_empty]⟩
  let W := Submodule.span (ZMod p) (A : Set V)
  have : Finite W := finite_span_of_finset A
  obtain ⟨π, hπ⟩ := LinearMap.exists_extend (LinearMap.id : W →ₗ[ZMod p] W)
  have hπ_mem : ∀ {v : V} (hv : v ∈ W), π v = ⟨v, hv⟩ := fun {v} hv ↦
    LinearMap.congr_fun hπ ⟨v, hv⟩
  let H := W →ₗ[ZMod p] (Fin m → ZMod p)
  have : Finite H := Finite.of_injective DFunLike.coe DFunLike.coe_injective
  let _ : Fintype H := Fintype.ofFinite H
  let S : Finset V := s • A - s • A
  have hmS : #S ≤ p ^ m := hm
  have hSW : ∀ {x : V}, x ∈ S → x ∈ W := fun {x} hx ↦ by
    rcases Finset.mem_sub.mp hx with ⟨u, hu, v, hv, rfl⟩
    exact Submodule.sub_mem _ (mem_span_of_mem_nsmul hu) (mem_span_of_mem_nsmul hv)
  have hsA : (s • A).Nonempty := hA.nsmul
  have h0S : (0 : V) ∈ S := hsA.zero_mem_sub
  let D : Finset V := S.erase 0
  have hD_lt : #D < p ^ m := by
    have hcard_S : 1 ≤ #S := Finset.card_pos.mpr ⟨0, h0S⟩
    have hD_eq : #D = #S - 1 := Finset.card_erase_of_mem h0S
    omega
  let bad : V → Finset H := fun d ↦
    if hd : d ∈ D then
      Finset.univ.filter fun ψ : H ↦ ψ ⟨d, hSW (Finset.mem_of_mem_erase hd)⟩ = 0
    else ∅
  have hbad_card : ∀ d ∈ D, (bad d).card * p ^ m = Fintype.card H := fun d hd ↦ by
    simp only [bad, hd, ↓reduceDIte]
    have hdne : (⟨d, hSW (Finset.mem_of_mem_erase hd)⟩ : W) ≠ 0 := by
      intro heq
      exact Finset.ne_of_mem_erase hd (congrArg Subtype.val heq)
    exact card_linearMap_eval_zero_mul (p := p) (m := m) (W := W)
      ⟨d, hSW (Finset.mem_of_mem_erase hd)⟩ hdne
  let allBad : Finset H := D.biUnion bad
  have hp_pos : 0 < p ^ m := pow_pos (Fact.out : p.Prime).pos m
  have hallBad_mul : allBad.card * p ^ m < Fintype.card H * p ^ m := by
    calc allBad.card * p ^ m
        ≤ (∑ d ∈ D, (bad d).card) * p ^ m :=
          Nat.mul_le_mul_right _ Finset.card_biUnion_le
      _ = ∑ d ∈ D, (bad d).card * p ^ m := Finset.sum_mul _ _ _
      _ = ∑ _d ∈ D, Fintype.card H := Finset.sum_congr rfl hbad_card
      _ = #D * Fintype.card H := by simp
      _ < p ^ m * Fintype.card H := Nat.mul_lt_mul_of_pos_right hD_lt Fintype.card_pos
      _ = Fintype.card H * p ^ m := Nat.mul_comm _ _
  have hallBad_lt : allBad.card < (Finset.univ : Finset H).card := by
    simpa [Finset.card_univ] using Nat.lt_of_mul_lt_mul_right hallBad_mul
  have hex : ∃ ψ : H, ψ ∉ allBad := by
    by_contra hall
    push Not at hall
    have hsub : (Finset.univ : Finset H) ⊆ allBad := fun ψ _ ↦ hall ψ
    exact hallBad_lt.not_ge (Finset.card_le_card hsub)
  obtain ⟨ψ, hψ⟩ := hex
  have hψ_ne : ∀ d (hd : d ∈ D), ψ ⟨d, hSW (Finset.mem_of_mem_erase hd)⟩ ≠ 0 := fun d hd h0 ↦
    hψ (Finset.mem_biUnion.mpr ⟨d, hd, by simp [bad, hd, h0]⟩)
  let φ : V →ₗ[ZMod p] (Fin m → ZMod p) := ψ.comp π
  have hker_diff : ∀ {u v : V}, u ∈ s • A → v ∈ s • A → φ u = φ v → u = v := by
    intro u v hu hv huv
    by_contra hne
    have hsub_mem : u - v ∈ S := Finset.sub_mem_sub hu hv
    have hsub_D : u - v ∈ D := Finset.mem_erase.mpr ⟨sub_ne_zero.mpr hne, hsub_mem⟩
    have hφ0 : φ (u - v) = 0 := by rw [map_sub, huv, sub_self]
    have hψ0 : ψ ⟨u - v, hSW hsub_mem⟩ = 0 := by
      simpa [φ, LinearMap.comp_apply, hπ_mem (hSW hsub_mem)] using hφ0
    exact hψ_ne (u - v) hsub_D hψ0
  refine ⟨φ, ?_, ?_⟩
  · refine ⟨fun a ha ↦ Finset.mem_coe.mpr (Finset.mem_image_of_mem φ ha), ?_, ?_⟩
    · intro a₁ ha₁ a₂ ha₂ haeq
      have ha₁s : s • a₁ ∈ s • A := nsmul_mem_nsmul ha₁ s
      have hsub1 : (s - 1) • a₁ + a₁ ∈ s • A := by
        rw [← succ_nsmul, Nat.sub_add_cancel hs]
        exact ha₁s
      have hsub2 : (s - 1) • a₁ + a₂ ∈ s • A := by
        have h1 : (s - 1) • a₁ ∈ (s - 1) • A := nsmul_mem_nsmul ha₁ (s - 1)
        have h2 : (s - 1) • a₁ + a₂ ∈ (s - 1) • A + A := Finset.add_mem_add h1 ha₂
        rwa [← succ_nsmul, Nat.sub_add_cancel hs] at h2
      have hφeq : φ ((s - 1) • a₁ + a₁) = φ ((s - 1) • a₁ + a₂) := by
        simp only [map_add, haeq]
      exact add_left_cancel (hker_diff hsub1 hsub2 hφeq)
    · intro y hy
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hy) with ⟨a, ha, rfl⟩
      exact ⟨a, Finset.mem_coe.mpr ha, rfl⟩
  · intro t₁ t₂ ht₁ ht₂ hcard₁ hcard₂
    constructor
    · intro hmap
      have ht₁S : t₁.sum ∈ s • A := by
        rw [← hcard₁]
        exact multiset_sum_mem_nsmul t₁ ht₁
      have ht₂S : t₂.sum ∈ s • A := by
        rw [← hcard₂]
        exact multiset_sum_mem_nsmul t₂ ht₂
      have hφeq : φ t₁.sum = φ t₂.sum := by
        simpa [map_multiset_sum] using hmap
      exact hker_diff ht₁S ht₂S hφeq
    · intro hsum
      have h1 : (t₁.map φ).sum = φ t₁.sum := by simp [map_multiset_sum]
      have h2 : (t₂.map φ).sum = φ t₂.sum := by simp [map_multiset_sum]
      rw [h1, h2, hsum]

/-- **Doubling corollary of Ruzsa's bounded-torsion Freiman modeling lemma**: if nonempty `A ⊆ V`
has doubling `#(A + A) ≤ K * #A`, then `A` is Freiman `s`-isomorphic to a subset of
`Fin m → ZMod p` of cardinality `p ^ m < p * K ^ (2 * s) * #A` and density at least
`1 / (p * K ^ (2 * s))`. -/
theorem ruzsa_freimanModel_boundedTorsion_doubling
    {p : ℕ} [Fact p.Prime]
    {V : Type*} [AddCommGroup V] [Module (ZMod p) V] [DecidableEq V]
    {A : Finset V} (hA : A.Nonempty) {s : ℕ} (hs : 1 ≤ s) {K : ℝ}
    (hK : (#(A + A) : ℝ) ≤ K * (#A : ℝ)) :
    ∃ (m : ℕ) (φ : V →ₗ[ZMod p] (Fin m → ZMod p)),
      (p ^ m : ℝ) < (p : ℝ) * (K ^ (2 * s) * (#A : ℝ)) ∧
      1 / ((p : ℝ) * K ^ (2 * s)) ≤
        (#(A.image φ) : ℝ) / (Fintype.card (Fin m → ZMod p) : ℝ) ∧
      IsAddFreimanIso s (A : Set V) ((A.image φ) : Set (Fin m → ZMod p)) φ := by
  have hp_gt1 : 1 < p := (Fact.out : p.Prime).one_lt
  have hA_pos : (0 : ℝ) < (#A : ℝ) := Nat.cast_pos.mpr hA.card_pos
  have hA_le_add : (#A : ℝ) ≤ (#(A + A) : ℝ) :=
    Nat.cast_le.mpr (Finset.card_le_card_add_left hA)
  have hK_ge1 : 1 ≤ K := by nlinarith
  have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one hK_ge1
  let S : Finset V := s • A - s • A
  have hS_nonempty : S.Nonempty := hA.nsmul.sub hA.nsmul
  have hS_pos : 0 < #S := hS_nonempty.card_pos
  have hPR_rat := Finset.pluennecke_ruzsa_inequality_nsmul_sub_nsmul_add hA A s s
  have hPR : (#S : ℝ) ≤ ((#(A + A) : ℝ) / (#A : ℝ)) ^ (s + s) * (#A : ℝ) := by
    have hPR' : (((#S : ℚ≥0) : ℝ) ≤
        ((((#(A + A) / #A : ℚ≥0) ^ (s + s) * #A : ℚ≥0) : ℚ≥0) : ℝ)) := by
      exact_mod_cast hPR_rat
    simpa [S] using hPR'
  have hPR_K : (#S : ℝ) ≤ K ^ (2 * s) * (#A : ℝ) := by
    have hdiv : (#(A + A) : ℝ) / (#A : ℝ) ≤ K := (div_le_iff₀ hA_pos).mpr hK
    calc (#S : ℝ) ≤ ((#(A + A) : ℝ) / (#A : ℝ)) ^ (s + s) * (#A : ℝ) := hPR
      _ ≤ K ^ (s + s) * (#A : ℝ) := by gcongr
      _ = K ^ (2 * s) * (#A : ℝ) := by rw [two_mul]
  have hex_pow : ∃ m : ℕ, #S ≤ p ^ m := ⟨#S, Nat.le_of_lt (Nat.lt_pow_self hp_gt1)⟩
  classical
  let m : ℕ := Nat.find hex_pow
  have hm_le : #S ≤ p ^ m := Nat.find_spec hex_pow
  have hm_lt : p ^ m < p * #S := by
    rcases Nat.eq_zero_or_pos m with hm0 | hm_pos
    · rw [hm0, pow_zero]
      calc (1 : ℕ) < p := hp_gt1
        _ ≤ p * #S := Nat.le_mul_of_pos_right p hS_pos
    · have hk : ¬ (#S ≤ p ^ (m - 1)) := Nat.find_min hex_pow (Nat.pred_lt hm_pos.ne')
      have hk_lt : p ^ (m - 1) < #S := Nat.lt_of_not_le hk
      calc p ^ m = p ^ ((m - 1) + 1) := by rw [Nat.sub_add_cancel hm_pos]
        _ = p * p ^ (m - 1) := by rw [pow_succ']
        _ < p * #S := Nat.mul_lt_mul_of_pos_left hk_lt (by omega)
  obtain ⟨φ, hφ⟩ := ruzsa_freimanModel_boundedTorsion (p := p) (A := A) hs hm_le
  have hcard_img : #(A.image φ) = #A :=
    Finset.card_image_of_injOn hφ.bijOn.injOn
  have hpm_lt : (p ^ m : ℝ) < (p : ℝ) * (K ^ (2 * s) * (#A : ℝ)) := by
    have hm_ltR : (p ^ m : ℝ) < (p : ℝ) * (#S : ℝ) := by exact_mod_cast hm_lt
    have hp_posR : (0 : ℝ) < (p : ℝ) := by positivity
    exact lt_of_lt_of_le hm_ltR (mul_le_mul_of_nonneg_left hPR_K hp_posR.le)
  have hpm_posR : (0 : ℝ) < (p ^ m : ℝ) := by positivity
  have hdens : 1 / ((p : ℝ) * K ^ (2 * s)) ≤
      (#(A.image φ) : ℝ) / (Fintype.card (Fin m → ZMod p) : ℝ) := by
    rw [hcard_img, Fintype.card_fun, Fintype.card_fin, ZMod.card, Nat.cast_pow]
    rw [div_le_div_iff₀ (by positivity) hpm_posR]
    linarith
  exact ⟨m, φ, hpm_lt, hdens, hφ⟩

end RuzsaBoundedTorsion

/-! ### 3. Roth–Meshulam and Ellenberg–Gijswijt Cap Set Bounds in `Fin n → ZMod 3` -/

section CapSetFourier

private noncomputable def f3Omega : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / 3)

private lemma f3Omega_cube : f3Omega ^ 3 = 1 := by
  dsimp [f3Omega]
  rw [← Complex.exp_nat_mul]
  have harg : (↑(3 : ℕ) : ℂ) * (2 * Real.pi * Complex.I / 3) = 2 * Real.pi * Complex.I := by
    push_cast; ring
  rw [harg]
  exact Complex.exp_two_pi_mul_I

private lemma f3Omega_ne_one : f3Omega ≠ 1 := by
  intro h
  have him : f3Omega.im = (1 : ℂ).im := congrArg Complex.im h
  have hsin_pos : 0 < Real.sin (2 * Real.pi / 3) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  have him_eq : f3Omega.im = Real.sin (2 * Real.pi / 3) := by
    dsimp [f3Omega]
    have heq : (2 * ↑Real.pi * Complex.I / 3 : ℂ) = ↑(2 * Real.pi / 3) * Complex.I := by
      push_cast; ring
    rw [heq]
    have hre : (↑(2 * Real.pi / 3) * Complex.I : ℂ).re = 0 := by simp
    have him' : (↑(2 * Real.pi / 3) * Complex.I : ℂ).im = 2 * Real.pi / 3 := by simp
    rw [Complex.exp_im, hre, Real.exp_zero, one_mul, him']
  rw [him_eq, Complex.one_im] at him
  linarith

private lemma one_add_f3Omega_add_sq : 1 + f3Omega + f3Omega ^ 2 = 0 := by
  have hmul : (f3Omega - 1) * (1 + f3Omega + f3Omega ^ 2) = 0 := by
    calc (f3Omega - 1) * (1 + f3Omega + f3Omega ^ 2) = f3Omega ^ 3 - 1 := by ring
      _ = 0 := by rw [f3Omega_cube, sub_self]
  exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr f3Omega_ne_one)

private lemma f3Omega_norm : ‖f3Omega‖ = 1 := by
  dsimp [f3Omega]
  have heq : (2 * ↑Real.pi * Complex.I / 3 : ℂ) = ↑(2 * Real.pi / 3) * Complex.I := by
    push_cast; ring
  rw [heq]
  exact Complex.norm_exp_ofReal_mul_I _

private lemma f3Omega_pow_zmod (a b : ZMod 3) :
    f3Omega ^ (a + b).val = f3Omega ^ a.val * f3Omega ^ b.val := by
  rw [ZMod.val_add, ← pow_add]
  have hdiv := Nat.div_add_mod (a.val + b.val) 3
  calc f3Omega ^ ((a.val + b.val) % 3)
      = 1 ^ ((a.val + b.val) / 3) * f3Omega ^ ((a.val + b.val) % 3) := by simp
    _ = (f3Omega ^ 3) ^ ((a.val + b.val) / 3) * f3Omega ^ ((a.val + b.val) % 3) := by
        rw [f3Omega_cube]
    _ = f3Omega ^ (3 * ((a.val + b.val) / 3) + (a.val + b.val) % 3) := by
        rw [← pow_mul, ← pow_add]
    _ = f3Omega ^ (a.val + b.val) := by rw [hdiv]

private lemma zmod3_cases (c : ZMod 3) : c = 0 ∨ c = 1 ∨ c = 2 := by
  fin_cases c
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

private lemma sum_zmod3 {M : Type*} [AddCommMonoid M] (f : ZMod 3 → M) :
    ∑ a : ZMod 3, f a = f 0 + f 1 + f 2 := by
  have huniv : (Finset.univ : Finset (ZMod 3)) = {0, 1, 2} := by decide
  rw [huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton, add_assoc]

private lemma f3Omega_sum_zmod3 (c : ZMod 3) :
    ∑ a : ZMod 3, f3Omega ^ (a * c).val = if c = 0 then (3 : ℂ) else 0 := by
  rcases zmod3_cases c with rfl | rfl | rfl
  · simp only [mul_zero, ZMod.val_zero, pow_zero, sum_const, card_univ, ZMod.card, nsmul_eq_mul,
      mul_one, ↓reduceIte]
    norm_num
  · have hc : (1 : ZMod 3) ≠ 0 := by decide
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hc, sum_zmod3]
    have h0 : ((0 : ZMod 3) * 1).val = 0 := by decide
    have h1 : ((1 : ZMod 3) * 1).val = 1 := by decide
    have h2 : ((2 : ZMod 3) * 1).val = 2 := by decide
    rw [h0, h1, h2, pow_zero, pow_one]
    exact one_add_f3Omega_add_sq
  · have hc : (2 : ZMod 3) ≠ 0 := by decide
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hc, sum_zmod3]
    have h0 : ((0 : ZMod 3) * 2).val = 0 := by decide
    have h1 : ((1 : ZMod 3) * 2).val = 2 := by decide
    have h2 : ((2 : ZMod 3) * 2).val = 1 := by decide
    rw [h0, h1, h2, pow_zero, pow_one]
    calc 1 + f3Omega ^ 2 + f3Omega = 1 + f3Omega + f3Omega ^ 2 := by ring
      _ = 0 := one_add_f3Omega_add_sq

private lemma conj_f3Omega : (starRingEnd ℂ) f3Omega = f3Omega ^ 2 := by
  have hmul : f3Omega * (starRingEnd ℂ) f3Omega = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, f3Omega_norm]
    norm_num
  have hmul2 : f3Omega * (f3Omega ^ 2) = 1 := by
    calc f3Omega * (f3Omega ^ 2) = f3Omega ^ 3 := by ring
      _ = 1 := f3Omega_cube
  have hne : f3Omega ≠ 0 := fun h0 ↦ by
    have := f3Omega_cube
    rw [h0] at this
    norm_num at this
  exact mul_left_cancel₀ hne (hmul.trans hmul2.symm)

private lemma conj_f3Omega_pow_val (a : ZMod 3) :
    (starRingEnd ℂ) (f3Omega ^ a.val) = f3Omega ^ (-a).val := by
  rcases zmod3_cases a with rfl | rfl | rfl
  · simp
  · have h1 : (1 : ZMod 3).val = 1 := by decide
    have hm1 : (-(1 : ZMod 3)).val = 2 := by decide
    rw [h1, hm1, pow_one, conj_f3Omega]
  · have h2 : (2 : ZMod 3).val = 2 := by decide
    have hm2 : (-(2 : ZMod 3)).val = 1 := by decide
    rw [h2, hm2, pow_one, map_pow, conj_f3Omega]
    calc (f3Omega ^ 2) ^ 2 = f3Omega ^ 3 * f3Omega := by ring
      _ = f3Omega := by rw [f3Omega_cube, one_mul]

private lemma f3Omega_prod_eq_pow {n : ℕ} (r x : Fin n → ZMod 3) :
    (∏ i : Fin n, f3Omega ^ (r i * x i).val) = f3Omega ^ (∑ i : Fin n, (r i * x i).val) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.prod_univ_succ, Fin.sum_univ_succ, pow_add, ih]

private lemma f3Omega_dot_add {n : ℕ} (r x y : Fin n → ZMod 3) :
    f3Omega ^ (∑ i : Fin n, (r i * (x i + y i)).val) =
      f3Omega ^ (∑ i : Fin n, (r i * x i).val) * f3Omega ^ (∑ i : Fin n, (r i * y i).val) := by
  rw [← f3Omega_prod_eq_pow, ← f3Omega_prod_eq_pow, ← f3Omega_prod_eq_pow,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [mul_add, f3Omega_pow_zmod]

private lemma f3Omega_dot_eq_dotProduct {n : ℕ} (r x : Fin n → ZMod 3) :
    f3Omega ^ (∑ i : Fin n, (r i * x i).val) = f3Omega ^ (r ⬝ᵥ x).val := by
  rw [← f3Omega_prod_eq_pow]
  have hdot : r ⬝ᵥ x = ∑ i : Fin n, r i * x i := rfl
  rw [hdot]
  clear hdot
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.prod_univ_succ, Fin.sum_univ_succ, f3Omega_pow_zmod]
    congr 1
    exact ih (r ∘ Fin.succ) (x ∘ Fin.succ)

/-- Additive Fourier transform of `A : Finset (Fin n → ZMod 3)` at frequency `r : Fin n → ZMod 3`,
defined via the primitive cube root of unity `ω = exp(2πi/3)`. -/
@[expose] noncomputable def f3Fourier {n : ℕ} (A : Finset (Fin n → ZMod 3))
    (r : Fin n → ZMod 3) : ℂ :=
  ∑ x ∈ A, Complex.exp (2 * Real.pi * Complex.I / 3) ^ (∑ i : Fin n, (r i * x i).val)

theorem f3Fourier_def {n : ℕ} (A : Finset (Fin n → ZMod 3)) (r : Fin n → ZMod 3) :
    f3Fourier A r = ∑ x ∈ A, Complex.exp (2 * Real.pi * Complex.I / 3) ^
      (∑ i : Fin n, (r i * x i).val) :=
  rfl

private lemma f3Fourier_eq_f3Omega {n : ℕ} (A : Finset (Fin n → ZMod 3)) (r : Fin n → ZMod 3) :
    f3Fourier A r = ∑ x ∈ A, f3Omega ^ (∑ i : Fin n, (r i * x i).val) :=
  rfl

@[simp]
theorem f3Fourier_zero {n : ℕ} (A : Finset (Fin n → ZMod 3)) :
    f3Fourier A 0 = (A.card : ℂ) := by
  simp [f3Fourier]

/-- Orthogonality of additive characters over `Fin n → ZMod 3`:
`∑ r, ω ^ (r · v) = 3^n` if `v = 0` and `0` otherwise. -/
theorem f3Fourier_orthogonality {n : ℕ} (v : Fin n → ZMod 3) :
    ∑ r : Fin n → ZMod 3, Complex.exp (2 * Real.pi * Complex.I / 3) ^
        (∑ i : Fin n, (r i * v i).val) =
      if v = 0 then (3 : ℂ) ^ n else 0 := by
  change ∑ r : Fin n → ZMod 3, f3Omega ^ (∑ i : Fin n, (r i * v i).val) =
      if v = 0 then (3 : ℂ) ^ n else 0
  have hprod : ∑ r : Fin n → ZMod 3, f3Omega ^ (∑ i : Fin n, (r i * v i).val) =
      ∏ i : Fin n, ∑ a : ZMod 3, f3Omega ^ (a * v i).val := by
    simp_rw [← f3Omega_prod_eq_pow]
    exact (Fintype.prod_sum fun i a ↦ f3Omega ^ (a * v i).val).symm
  rw [hprod]
  simp_rw [f3Omega_sum_zmod3]
  by_cases hv : v = 0
  · subst hv
    simp
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hv]
    have hex : ∃ i : Fin n, v i ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hv (funext hall)
    rcases hex with ⟨i₀, hi₀⟩
    refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
    simp [hi₀]

private lemma f3Fourier_conj {n : ℕ} (A : Finset (Fin n → ZMod 3)) (r : Fin n → ZMod 3) :
    (starRingEnd ℂ) (f3Fourier A r) =
      ∑ x ∈ A, f3Omega ^ (∑ i : Fin n, (r i * (-x i)).val) := by
  rw [f3Fourier_eq_f3Omega, map_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [← f3Omega_prod_eq_pow, ← f3Omega_prod_eq_pow, map_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [conj_f3Omega_pow_val, mul_neg]

/-- Parseval's identity for the additive Fourier transform over `Fin n → ZMod 3`:
`∑ r, ‖f3Fourier A r‖ ^ 2 = 3 ^ n * #A`. -/
theorem f3Fourier_parseval {n : ℕ} (A : Finset (Fin n → ZMod 3)) :
    ∑ r : Fin n → ZMod 3, ‖f3Fourier A r‖ ^ 2 = (3 : ℝ) ^ n * (A.card : ℝ) := by
  have hC : (∑ r : Fin n → ZMod 3, ((‖f3Fourier A r‖ ^ 2 : ℝ) : ℂ)) =
      (((3 : ℝ) ^ n * (A.card : ℝ) : ℝ) : ℂ) := by
    calc (∑ r : Fin n → ZMod 3, ((‖f3Fourier A r‖ ^ 2 : ℝ) : ℂ))
        = ∑ r : Fin n → ZMod 3, f3Fourier A r * (starRingEnd ℂ) (f3Fourier A r) := by
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      _ = ∑ r : Fin n → ZMod 3, ∑ x ∈ A, ∑ y ∈ A,
            f3Omega ^ (∑ i : Fin n, (r i * (x i - y i)).val) := by
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [f3Fourier_conj, f3Fourier_eq_f3Omega, Finset.sum_mul]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          have hy : (fun i ↦ -y i) = -y := rfl
          calc f3Omega ^ (∑ i, (r i * x i).val) * f3Omega ^ (∑ i, (r i * (-y i)).val)
              = f3Omega ^ (∑ i, (r i * x i).val) * f3Omega ^ (∑ i, (r i * (-y) i).val) := rfl
            _ = f3Omega ^ (∑ i, (r i * (x i + (-y) i)).val) := (f3Omega_dot_add r x (-y)).symm
            _ = f3Omega ^ (∑ i, (r i * (x i - y i)).val) := by
                congr 2; ext i; simp [sub_eq_add_neg]
      _ = ∑ x ∈ A, ∑ y ∈ A, ∑ r : Fin n → ZMod 3,
            f3Omega ^ (∑ i : Fin n, (r i * (x i - y i)).val) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_comm
      _ = ∑ x ∈ A, ∑ y ∈ A, (if x - y = 0 then (3 : ℂ) ^ n else 0) := by
          refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
          exact f3Fourier_orthogonality (x - y)
      _ = ∑ x ∈ A, (3 : ℂ) ^ n := by
          refine Finset.sum_congr rfl fun x hx ↦ ?_
          have hsub : ∀ y : Fin n → ZMod 3, x - y = 0 ↔ y = x := fun y ↦ by
            rw [sub_eq_zero, eq_comm]
          simp [hsub, hx]
      _ = (((3 : ℝ) ^ n * (A.card : ℝ) : ℝ) : ℂ) := by
          simp [mul_comm]
  exact Complex.ofReal_injective (by simpa using hC)

/-- Triple-sum identity for cap sets in `Fin n → ZMod 3`:
`∑ r, (f3Fourier A r) ^ 3 = 3 ^ n * #A`. -/
theorem f3Fourier_cubeSum_of_threeAPFree {n : ℕ} {A : Finset (Fin n → ZMod 3)}
    (hA : A.IsCapSet) :
    ∑ r : Fin n → ZMod 3, (f3Fourier A r) ^ 3 = (3 : ℂ) ^ n * (A.card : ℂ) := by
  have hpow : ∀ r : Fin n → ZMod 3,
      (f3Fourier A r) ^ 3 =
        ∑ x ∈ A, ∑ y ∈ A, ∑ z ∈ A,
          f3Omega ^ (∑ i : Fin n, (r i * (x i + y i + z i)).val) := fun r ↦ by
    rw [pow_three, f3Fourier_eq_f3Omega]
    calc (∑ x ∈ A, f3Omega ^ (∑ i, (r i * x i).val)) *
          ((∑ y ∈ A, f3Omega ^ (∑ i, (r i * y i).val)) *
            (∑ z ∈ A, f3Omega ^ (∑ i, (r i * z i).val)))
        = ∑ x ∈ A, f3Omega ^ (∑ i, (r i * x i).val) *
            ((∑ y ∈ A, f3Omega ^ (∑ i, (r i * y i).val)) *
              (∑ z ∈ A, f3Omega ^ (∑ i, (r i * z i).val))) := Finset.sum_mul _ _ _
      _ = ∑ x ∈ A, ∑ y ∈ A, f3Omega ^ (∑ i, (r i * x i).val) *
            (f3Omega ^ (∑ i, (r i * y i).val) *
              (∑ z ∈ A, f3Omega ^ (∑ i, (r i * z i).val))) := by
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [Finset.sum_mul, Finset.mul_sum]
      _ = ∑ x ∈ A, ∑ y ∈ A, ∑ z ∈ A,
            f3Omega ^ (∑ i, (r i * x i).val) *
              (f3Omega ^ (∑ i, (r i * y i).val) * f3Omega ^ (∑ i, (r i * z i).val)) := by
          refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
          rw [Finset.mul_sum, Finset.mul_sum]
      _ = ∑ x ∈ A, ∑ y ∈ A, ∑ z ∈ A,
            f3Omega ^ (∑ i, (r i * (x i + y i + z i)).val) := by
          refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦
            Finset.sum_congr rfl fun z _ ↦ ?_
          rw [← f3Omega_dot_add, ← f3Omega_dot_add]
          congr 2
          ext i
          ring
  simp_rw [hpow]
  rw [Finset.sum_comm]
  calc ∑ x ∈ A, ∑ r : Fin n → ZMod 3, ∑ y ∈ A, ∑ z ∈ A,
        f3Omega ^ (∑ i : Fin n, (r i * (x i + y i + z i)).val)
      = ∑ x ∈ A, ∑ y ∈ A, ∑ r : Fin n → ZMod 3, ∑ z ∈ A,
          f3Omega ^ (∑ i : Fin n, (r i * (x i + y i + z i)).val) := by
        refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_comm
    _ = ∑ x ∈ A, ∑ y ∈ A, ∑ z ∈ A, ∑ r : Fin n → ZMod 3,
          f3Omega ^ (∑ i : Fin n, (r i * (x i + y i + z i)).val) := by
        refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ Finset.sum_comm
    _ = ∑ x ∈ A, ∑ y ∈ A, ∑ z ∈ A, (if x + y + z = 0 then (3 : ℂ) ^ n else 0) := by
        refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦
          Finset.sum_congr rfl fun z _ ↦ f3Fourier_orthogonality (x + y + z)
    _ = ∑ x ∈ A, (3 : ℂ) ^ n := by
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        have hdiag : ∀ y ∈ A, ∀ z ∈ A, x + y + z = 0 ↔ y = x ∧ z = x := by
          intro y hy z hz
          constructor
          · intro h0
            rcases hA x hx y hy z hz h0 with ⟨hxy, hyz⟩
            exact ⟨hxy.symm, hyz.symm.trans hxy.symm⟩
          · rintro ⟨hyx, hzx⟩
            rw [hyx, hzx]
            ext i
            have hi : x i + x i + x i = 3 * x i := by ring
            rw [Pi.add_apply, Pi.add_apply, Pi.zero_apply, hi]
            have h3 : (3 : ZMod 3) = 0 := rfl
            rw [h3, zero_mul]
        calc ∑ y ∈ A, ∑ z ∈ A, (if x + y + z = 0 then (3 : ℂ) ^ n else 0)
            = ∑ y ∈ A, ∑ z ∈ A, (if y = x ∧ z = x then (3 : ℂ) ^ n else 0) := by
              refine Finset.sum_congr rfl fun y hy ↦ Finset.sum_congr rfl fun z hz ↦ ?_
              simp [hdiag y hy z hz]
          _ = ∑ y ∈ A, (if y = x then (3 : ℂ) ^ n else 0) := by
              refine Finset.sum_congr rfl fun y _ ↦ ?_
              by_cases hyx : y = x
              · subst hyx
                simp [hx]
              · simp [hyx]
          _ = (3 : ℂ) ^ n := by simp [hx]
    _ = (3 : ℂ) ^ n * (A.card : ℂ) := by simp [mul_comm]

/-- Nonzero large Fourier coefficient for cap sets in `Fin n → ZMod 3`:
for `n ≥ 1`, there exists `r ≠ 0` with `‖f3Fourier A r‖ ≥ #A ^ 2 / 3 ^ n - 1`. -/
theorem f3Fourier_exists_ne_zero_norm_ge {n : ℕ} (hn : 1 ≤ n) {A : Finset (Fin n → ZMod 3)}
    (hA : A.IsCapSet) :
    ∃ r ≠ 0, (#A : ℝ) ^ 2 / (3 : ℝ) ^ n - 1 ≤ ‖f3Fourier A r‖ := by
  classical
  let R : Finset (Fin n → ZMod 3) := Finset.univ.erase 0
  let i₀ : Fin n := ⟨0, hn⟩
  let r₀ : Fin n → ZMod 3 := Pi.single i₀ 1
  have hr₀_ne : r₀ ≠ 0 := by
    intro h0
    have hval := congrFun h0 i₀
    simp [r₀] at hval
  have hr₀_mem : r₀ ∈ R := Finset.mem_erase.mpr ⟨hr₀_ne, Finset.mem_univ _⟩
  have hR_ne : R.Nonempty := ⟨r₀, hr₀_mem⟩
  by_cases hsmall : (#A : ℝ) ^ 2 ≤ (3 : ℝ) ^ n
  · refine ⟨r₀, hr₀_ne, ?_⟩
    have hsub : (#A : ℝ) ^ 2 / (3 : ℝ) ^ n - 1 ≤ 0 := by
      have h3 : (0 : ℝ) < (3 : ℝ) ^ n := by positivity
      rw [sub_nonpos, div_le_one h3]
      exact hsmall
    exact hsub.trans (norm_nonneg _)
  · push Not at hsmall
    have hA_pos : 0 < A.card := by
      by_contra h0
      have h0' : A.card = 0 := by omega
      rw [h0'] at hsmall
      norm_num at hsmall
      have : (0 : ℝ) ≤ (3 : ℝ) ^ n := by positivity
      linarith
    have hA_lt : A.card < 3 ^ n := by
      have hle : A.card ≤ (Finset.univ : Finset (Fin n → ZMod 3)).card := Finset.card_le_univ A
      have hcard_univ : (Finset.univ : Finset (Fin n → ZMod 3)).card = 3 ^ n := by
        simp [Fintype.card_pi, ZMod.card]
      rw [hcard_univ] at hle
      rcases eq_or_lt_of_le hle with heq | hlt
      · exfalso
        have hA_univ : A = Finset.univ :=
          Finset.eq_univ_of_card A (by rw [Fintype.card_pi]; simp [ZMod.card, heq])
        have hmem0 : (0 : Fin n → ZMod 3) ∈ A := by rw [hA_univ]; exact Finset.mem_univ _
        have hmem1 : r₀ ∈ A := by rw [hA_univ]; exact Finset.mem_univ _
        have hmem2 : (r₀ + r₀ : Fin n → ZMod 3) ∈ A := by
          rw [hA_univ]; exact Finset.mem_univ _
        have hsum : (0 : Fin n → ZMod 3) + r₀ + (r₀ + r₀) = 0 := by
          ext i
          have h3r : r₀ i + (r₀ i + r₀ i) = 3 * r₀ i := by ring
          have h3 : (3 : ZMod 3) = 0 := rfl
          simp only [Pi.add_apply, Pi.zero_apply, zero_add]
          rw [h3r, h3, zero_mul]
        have h0eq := (hA 0 hmem0 r₀ hmem1 (r₀ + r₀) hmem2 hsum).1
        exact hr₀_ne h0eq.symm
      · exact hlt
    obtain ⟨r, hrR, hrmax⟩ := Finset.exists_max_image R (fun r ↦ ‖f3Fourier A r‖) hR_ne
    have hr_ne : r ≠ 0 := (Finset.mem_erase.mp hrR).1
    refine ⟨r, hr_ne, ?_⟩
    have hsplit_cube :
        ((A.card : ℂ)) ^ 3 + ∑ s ∈ R, (f3Fourier A s) ^ 3 = (3 : ℂ) ^ n * (A.card : ℂ) := by
      have hcube := f3Fourier_cubeSum_of_threeAPFree hA
      have h0mem : (0 : Fin n → ZMod 3) ∈ (Finset.univ : Finset (Fin n → ZMod 3)) :=
        Finset.mem_univ _
      rw [← Finset.add_sum_erase Finset.univ (fun s ↦ (f3Fourier A s) ^ 3) h0mem] at hcube
      simpa [R] using hcube
    have hneg_sum :
        ((A.card : ℝ) ^ 3 - (3 : ℝ) ^ n * (A.card : ℝ) : ℝ) =
          -(∑ s ∈ R, (f3Fourier A s) ^ 3).re := by
      have hre := congrArg Complex.re hsplit_cube
      rw [Complex.add_re] at hre
      have h0 : (((A.card : ℂ)) ^ 3).re = (A.card : ℝ) ^ 3 := by norm_cast
      have h1 : ((3 : ℂ) ^ n * (A.card : ℂ)).re = (3 : ℝ) ^ n * (A.card : ℝ) := by norm_cast
      rw [h0, h1] at hre
      linarith
    have hre_bound :
        (A.card : ℝ) ^ 3 - (3 : ℝ) ^ n * (A.card : ℝ) ≤ ∑ s ∈ R, ‖f3Fourier A s‖ ^ 3 := by
      rw [hneg_sum]
      calc -(∑ s ∈ R, (f3Fourier A s) ^ 3).re
          ≤ |((∑ s ∈ R, (f3Fourier A s) ^ 3)).re| := neg_le_abs _
        _ ≤ ‖∑ s ∈ R, (f3Fourier A s) ^ 3‖ := Complex.abs_re_le_norm _
        _ ≤ ∑ s ∈ R, ‖(f3Fourier A s) ^ 3‖ := norm_sum_le _ _
        _ = ∑ s ∈ R, ‖f3Fourier A s‖ ^ 3 := by
            refine Finset.sum_congr rfl fun s _ ↦ Complex.norm_pow _ 3
    have hsplit_parseval :
        ∑ s ∈ R, ‖f3Fourier A s‖ ^ 2 = (3 : ℝ) ^ n * (A.card : ℝ) - (A.card : ℝ) ^ 2 := by
      have hp := f3Fourier_parseval A
      have h0mem : (0 : Fin n → ZMod 3) ∈ (Finset.univ : Finset (Fin n → ZMod 3)) :=
        Finset.mem_univ _
      rw [← Finset.add_sum_erase Finset.univ (fun s ↦ ‖f3Fourier A s‖ ^ 2) h0mem] at hp
      have h0norm : ‖f3Fourier A 0‖ ^ 2 = (A.card : ℝ) ^ 2 := by
        rw [f3Fourier_zero, Complex.norm_natCast]
      rw [h0norm] at hp
      linarith
    have hcube_le :
        ∑ s ∈ R, ‖f3Fourier A s‖ ^ 3 ≤
          ‖f3Fourier A r‖ * ((3 : ℝ) ^ n * (A.card : ℝ) - (A.card : ℝ) ^ 2) := by
      rw [← hsplit_parseval, Finset.mul_sum]
      refine Finset.sum_le_sum fun s hs ↦ ?_
      have hs_le : ‖f3Fourier A s‖ ≤ ‖f3Fourier A r‖ := hrmax s hs
      have hs_sq : 0 ≤ ‖f3Fourier A s‖ ^ 2 := sq_nonneg _
      calc ‖f3Fourier A s‖ ^ 3 = ‖f3Fourier A s‖ * ‖f3Fourier A s‖ ^ 2 := by ring
        _ ≤ ‖f3Fourier A r‖ * ‖f3Fourier A s‖ ^ 2 := mul_le_mul_of_nonneg_right hs_le hs_sq
    have hden_pos : 0 < (3 : ℝ) ^ n * (A.card : ℝ) - (A.card : ℝ) ^ 2 := by
      have h3lt : (A.card : ℝ) < (3 : ℝ) ^ n := by exact_mod_cast hA_lt
      have hA_posR : (0 : ℝ) < (A.card : ℝ) := by exact_mod_cast hA_pos
      nlinarith
    have hcomb :
        (A.card : ℝ) ^ 3 - (3 : ℝ) ^ n * (A.card : ℝ) ≤
          ‖f3Fourier A r‖ * ((3 : ℝ) ^ n * (A.card : ℝ) - (A.card : ℝ) ^ 2) :=
      hre_bound.trans hcube_le
    have hdiv_ge :
        ((A.card : ℝ) ^ 3 - (3 : ℝ) ^ n * (A.card : ℝ)) /
          ((3 : ℝ) ^ n * (A.card : ℝ) - (A.card : ℝ) ^ 2) ≤ ‖f3Fourier A r‖ :=
      (div_le_iff₀ hden_pos).mpr hcomb
    have h3_pos : (0 : ℝ) < (3 : ℝ) ^ n := by positivity
    have hA_posR : (0 : ℝ) < (A.card : ℝ) := by exact_mod_cast hA_pos
    have h3_sub_pos : (0 : ℝ) < (3 : ℝ) ^ n - (A.card : ℝ) := by
      have h3lt : (A.card : ℝ) < (3 : ℝ) ^ n := by exact_mod_cast hA_lt
      linarith
    have hnum_pos : (0 : ℝ) < (A.card : ℝ) ^ 2 - (3 : ℝ) ^ n := by linarith
    have hid_lhs :
        ((A.card : ℝ) ^ 2 / (3 : ℝ) ^ n - 1) =
          ((A.card : ℝ) ^ 2 - (3 : ℝ) ^ n) / (3 : ℝ) ^ n := by
      field_simp
    have hid_rhs :
        ((A.card : ℝ) ^ 3 - (3 : ℝ) ^ n * (A.card : ℝ)) /
          ((3 : ℝ) ^ n * (A.card : ℝ) - (A.card : ℝ) ^ 2) =
          ((A.card : ℝ) ^ 2 - (3 : ℝ) ^ n) / ((3 : ℝ) ^ n - (A.card : ℝ)) := by
      have hAne : (A.card : ℝ) ≠ 0 := hA_posR.ne'
      field_simp
    have hmono_den :
        ((A.card : ℝ) ^ 2 - (3 : ℝ) ^ n) / (3 : ℝ) ^ n ≤
          ((A.card : ℝ) ^ 2 - (3 : ℝ) ^ n) / ((3 : ℝ) ^ n - (A.card : ℝ)) := by
      refine div_le_div_of_nonneg_left hnum_pos.le h3_sub_pos ?_
      linarith
    linarith

/-- Hyperplane-slice bound on Fourier coefficients in `Fin n → ZMod 3`:
`‖f3Fourier A r‖ ≤ 3 * M - #A`, where `M = max_c #(A ∩ {r · x = c})`. -/
theorem f3Fourier_norm_le_three_mul_max_slice {n : ℕ} (A : Finset (Fin n → ZMod 3))
    (r : Fin n → ZMod 3) :
    ∃ c : ZMod 3,
      ‖f3Fourier A r‖ ≤ 3 * ((A.capSlice r c).card : ℝ) - (A.card : ℝ) := by
  classical
  have huniv_ne : (Finset.univ : Finset (ZMod 3)).Nonempty := ⟨0, Finset.mem_univ _⟩
  obtain ⟨c₀, _, hc₀_max⟩ :=
    Finset.exists_max_image (Finset.univ : Finset (ZMod 3))
      (fun c ↦ (A.capSlice r c).card) huniv_ne
  refine ⟨c₀, ?_⟩
  let M : ℕ := (A.capSlice r c₀).card
  have hf_slice :
      f3Fourier A r = ∑ c : ZMod 3, ((A.capSlice r c).card : ℂ) * f3Omega ^ c.val := by
    rw [f3Fourier_eq_f3Omega]
    have hpart :
        ∑ x ∈ A, f3Omega ^ (∑ i : Fin n, (r i * x i).val) =
          ∑ c ∈ (Finset.univ : Finset (ZMod 3)),
            ∑ x ∈ A.filter (fun v ↦ r ⬝ᵥ v = c),
              f3Omega ^ (∑ i : Fin n, (r i * x i).val) := by
      rw [← Finset.sum_fiberwise_of_maps_to (fun x _ ↦ Finset.mem_univ (r ⬝ᵥ x))]
    rw [hpart]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    have hterm : ∀ x ∈ A.filter (fun v ↦ r ⬝ᵥ v = c),
        f3Omega ^ (∑ i : Fin n, (r i * x i).val) = f3Omega ^ c.val := fun x hx ↦ by
      rw [f3Omega_dot_eq_dotProduct, (Finset.mem_filter.mp hx).2]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, Finset.capSlice_def]
  have hsum_omega : ∑ c : ZMod 3, f3Omega ^ c.val = 0 := by
    rw [sum_zmod3]
    have h0 : (0 : ZMod 3).val = 0 := by decide
    have h1 : (1 : ZMod 3).val = 1 := by decide
    have h2 : (2 : ZMod 3).val = 2 := by decide
    rw [h0, h1, h2, pow_zero, pow_one]
    exact one_add_f3Omega_add_sq
  have hshift :
      f3Fourier A r =
        ∑ c : ZMod 3, (((A.capSlice r c).card : ℂ) - (M : ℂ)) * f3Omega ^ c.val := by
    rw [hf_slice]
    have hzero : (M : ℂ) * ∑ c : ZMod 3, f3Omega ^ c.val = 0 := by rw [hsum_omega, mul_zero]
    calc ∑ c : ZMod 3, ((A.capSlice r c).card : ℂ) * f3Omega ^ c.val
        = ∑ c : ZMod 3, ((A.capSlice r c).card : ℂ) * f3Omega ^ c.val -
            (M : ℂ) * ∑ c : ZMod 3, f3Omega ^ c.val := by rw [hzero, sub_zero]
      _ = ∑ c : ZMod 3, (((A.capSlice r c).card : ℂ) - (M : ℂ)) * f3Omega ^ c.val := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun c _ ↦ by ring
  have hnorm_sum :
      ‖f3Fourier A r‖ ≤
        ∑ c : ZMod 3, ((M : ℝ) - ((A.capSlice r c).card : ℝ)) := by
    rw [hshift]
    refine (norm_sum_le _ _).trans ?_
    refine Finset.sum_le_sum fun c _ ↦ ?_
    rw [norm_mul, Complex.norm_pow, f3Omega_norm, one_pow, mul_one]
    have hMc : ((A.capSlice r c).card : ℝ) ≤ (M : ℝ) := by
      exact_mod_cast hc₀_max c (Finset.mem_univ _)
    have hdiff :
        (((A.capSlice r c).card : ℂ) - (M : ℂ)) =
          (-(((M : ℝ) - ((A.capSlice r c).card : ℝ)) : ℝ) : ℂ) := by
      push_cast; ring
    rw [hdiff, norm_neg, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  have hsum_cards : ∑ c : ZMod 3, ((A.capSlice r c).card : ℝ) = (A.card : ℝ) := by
    exact_mod_cast Finset.sum_card_capSlice A r
  have hsum_diff :
      ∑ c : ZMod 3, ((M : ℝ) - ((A.capSlice r c).card : ℝ)) = 3 * (M : ℝ) - (A.card : ℝ) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul,
      hsum_cards]
    norm_num
  exact hnorm_sum.trans_eq hsum_diff

/-- Fourier density-increment step for cap sets in `Fin (n + 1) → ZMod 3`: if `A` is a cap set
with density `α = #A / 3 ^ (n + 1)`, there is a cap set `A' ⊆ Fin n → ZMod 3` of density
`α' = #A' / 3 ^ n ≥ α + α ^ 2 - 3 ^ (-(n + 1) : ℤ)`. -/
theorem f3CapSet_densityIncrement {n : ℕ} {A : Finset (Fin (n + 1) → ZMod 3)}
    (hA : A.IsCapSet) :
    ∃ A' : Finset (Fin n → ZMod 3),
      A'.IsCapSet ∧
      (#A : ℝ) / (3 : ℝ) ^ (n + 1) +
          ((#A : ℝ) / (3 : ℝ) ^ (n + 1)) ^ 2 - (3 : ℝ) ^ (-(n + 1 : ℤ)) ≤
        (#A' : ℝ) / (3 : ℝ) ^ n := by
  obtain ⟨r, hr_ne, hfourier⟩ := f3Fourier_exists_ne_zero_norm_ge (Nat.succ_pos n) hA
  obtain ⟨c, hslice⟩ := f3Fourier_norm_le_three_mul_max_slice A r
  have hex_coord : ∃ i₀ : Fin (n + 1), r i₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hr_ne (funext hall)
  rcases hex_coord with ⟨i₀, hi₀⟩
  obtain ⟨A', hA'cap, hA'card, _⟩ := Finset.exists_capSlice_pullback i₀ hi₀ c hA
  refine ⟨A', hA'cap, ?_⟩
  have hcomb : (#A : ℝ) ^ 2 / (3 : ℝ) ^ (n + 1) - 1 ≤
      3 * ((A'.card : ℝ)) - (#A : ℝ) := by
    rw [hA'card]
    exact hfourier.trans hslice
  have h3_pos : (0 : ℝ) < (3 : ℝ) ^ (n + 1) := by positivity
  have h3n_pos : (0 : ℝ) < (3 : ℝ) ^ n := by positivity
  have hcomb' : (#A : ℝ) / (3 : ℝ) ^ (n + 1) + (#A : ℝ) ^ 2 / ((3 : ℝ) ^ (n + 1)) ^ 2 -
      1 / (3 : ℝ) ^ (n + 1) ≤ (A'.card : ℝ) / (3 : ℝ) ^ n := by
    have hdiv : ((#A : ℝ) ^ 2 / (3 : ℝ) ^ (n + 1) - 1 + (#A : ℝ)) / (3 : ℝ) ^ (n + 1) ≤
        3 * (A'.card : ℝ) / (3 : ℝ) ^ (n + 1) := by
      refine div_le_div_of_nonneg_right (by linarith) h3_pos.le
    have hlhs : ((#A : ℝ) ^ 2 / (3 : ℝ) ^ (n + 1) - 1 + (#A : ℝ)) / (3 : ℝ) ^ (n + 1) =
        (#A : ℝ) / (3 : ℝ) ^ (n + 1) + (#A : ℝ) ^ 2 / ((3 : ℝ) ^ (n + 1)) ^ 2 -
          1 / (3 : ℝ) ^ (n + 1) := by
      field_simp
      ring
    have hrhs : 3 * (A'.card : ℝ) / (3 : ℝ) ^ (n + 1) = (A'.card : ℝ) / (3 : ℝ) ^ n := by
      rw [pow_succ']
      field_simp
    linarith
  have hzpow : (3 : ℝ) ^ (-(n + 1 : ℤ)) = 1 / (3 : ℝ) ^ (n + 1) := by
    rw [zpow_neg, one_div]
    norm_cast
  have hsq : ((#A : ℝ) / (3 : ℝ) ^ (n + 1)) ^ 2 = (#A : ℝ) ^ 2 / ((3 : ℝ) ^ (n + 1)) ^ 2 := by
    ring
  linarith

/-- **Roth–Meshulam Fourier density-increment bound** for cap sets in `𝔽_3^n`:
every `3`-AP-free subset `A ⊆ Fin n → ZMod 3` (`n ≥ 1`) satisfies `#A ≤ 2 * 3 ^ n / n`. -/
theorem meshulam_f3nCapSet_fourierDensityBound :
    ∀ {n : ℕ}, 1 ≤ n → ∀ {A : Finset (Fin n → ZMod 3)},
      ThreeAPFree (A : Set (Fin n → ZMod 3)) →
      (A.card : ℝ) ≤ 2 * (3 : ℝ) ^ n / (n : ℝ)
  | 0, hn, _, _ => by omega
  | 1, _, A, _ => by
    have hle : A.card ≤ 3 ^ 1 := by
      have hsub := Finset.card_le_univ A
      simpa [Fintype.card_pi, ZMod.card] using hsub
    have hleR : (A.card : ℝ) ≤ 3 := by exact_mod_cast hle
    norm_num
    linarith
  | 2, _, A, _ => by
    have hle : A.card ≤ 3 ^ 2 := by
      have hsub := Finset.card_le_univ A
      simpa [Fintype.card_pi, ZMod.card] using hsub
    have hleR : (A.card : ℝ) ≤ 9 := by exact_mod_cast hle
    norm_num
    linarith
  | m + 3, _, A, hA => by
    have hcap : A.IsCapSet := by
      rw [Finset.isCapSet_iff_threeAPFree]
      intro x hx y hy z hz hxyz
      rw [two_nsmul] at hxyz
      have hxy := hA hx hy hz hxyz
      exact ⟨hxy, hA.eq_right hx hy hz hxyz⟩
    by_contra hgt
    push Not at hgt
    have h3pos : (0 : ℝ) < (3 : ℝ) ^ (m + 3) := by positivity
    have hα : 2 / ((m + 3 : ℕ) : ℝ) < (A.card : ℝ) / (3 : ℝ) ^ (m + 3) := by
      have hmpos : (0 : ℝ) < ((m + 3 : ℕ) : ℝ) := by positivity
      have hmul : 2 * (3 : ℝ) ^ (m + 3) < (A.card : ℝ) * ((m + 3 : ℕ) : ℝ) :=
        (div_lt_iff₀ hmpos).mp (by simpa using hgt)
      rw [div_lt_div_iff₀ hmpos h3pos]
      linarith
    obtain ⟨A', hA'cap, hA'dens⟩ := f3CapSet_densityIncrement hcap
    have hA'3ap : ThreeAPFree (A' : Set (Fin (m + 2) → ZMod 3)) := by
      intro x hx y hy z hz hxyz
      have hxyz' : x + z = 2 • y := by rwa [two_nsmul]
      exact ((Finset.isCapSet_iff_threeAPFree A').mp hA'cap x hx y hy z hz hxyz').1
    have hIH := meshulam_f3nCapSet_fourierDensityBound (n := m + 2) (by omega) hA'3ap
    have hA'le : (A'.card : ℝ) / (3 : ℝ) ^ (m + 2) ≤ 2 / ((m + 2 : ℕ) : ℝ) := by
      have h3m2 : (0 : ℝ) < (3 : ℝ) ^ (m + 2) := by positivity
      have hm2 : (0 : ℝ) < ((m + 2 : ℕ) : ℝ) := by positivity
      have hmul : (A'.card : ℝ) * ((m + 2 : ℕ) : ℝ) ≤ 2 * (3 : ℝ) ^ (m + 2) :=
        (le_div_iff₀ hm2).mp (by simpa using hIH)
      rw [div_le_div_iff₀ h3m2 hm2]
      linarith
    have hquad_lt :
        2 / ((m + 3 : ℕ) : ℝ) + (2 / ((m + 3 : ℕ) : ℝ)) ^ 2 - (3 : ℝ) ^ (-(m + 3 : ℤ)) <
          (A.card : ℝ) / (3 : ℝ) ^ (m + 3) +
            ((A.card : ℝ) / (3 : ℝ) ^ (m + 3)) ^ 2 - (3 : ℝ) ^ (-(m + 3 : ℤ)) := by
      have h0le : (0 : ℝ) ≤ 2 / ((m + 3 : ℕ) : ℝ) := by positivity
      have hsq_lt : (2 / ((m + 3 : ℕ) : ℝ)) ^ 2 < ((A.card : ℝ) / (3 : ℝ) ^ (m + 3)) ^ 2 := by
        gcongr
      linarith
    have hpow3_ge : ∀ k : ℕ, (k + 3) ^ 2 * (k + 2) ≤ 2 * 3 ^ (k + 3) * (k + 1) := by
      intro k
      induction k with
      | zero => norm_num
      | succ k ih =>
        have h1 : (k + 4) ^ 2 * (k + 3) ≤ 3 * ((k + 3) ^ 2 * (k + 2)) := by nlinarith
        have h2 : 3 * (2 * 3 ^ (k + 3) * (k + 1)) ≤ 2 * 3 ^ (k + 4) * (k + 2) := by
          have hpow : 3 ^ (k + 3) * 3 = 3 ^ (k + 4) := by rw [← pow_succ]
          have hle1 : k + 1 ≤ k + 2 := by omega
          calc 3 * (2 * 3 ^ (k + 3) * (k + 1))
              = 2 * (3 ^ (k + 3) * 3) * (k + 1) := by ring
            _ = 2 * 3 ^ (k + 4) * (k + 1) := by rw [hpow]
            _ ≤ 2 * 3 ^ (k + 4) * (k + 2) := Nat.mul_le_mul_left _ hle1
        exact h1.trans ((Nat.mul_le_mul_left 3 ih).trans h2)
    have hpow3_geR :
        (((m + 3 : ℕ) : ℝ)) ^ 2 * ((m + 2 : ℕ) : ℝ) ≤
          2 * (3 : ℝ) ^ (m + 3) * ((m + 1 : ℕ) : ℝ) := by
      exact_mod_cast hpow3_ge m
    have hzpow : (3 : ℝ) ^ (-(m + 3 : ℤ)) = 1 / (3 : ℝ) ^ (m + 3) := by
      rw [zpow_neg, one_div]
      norm_cast
    have hgap :
        2 / ((m + 2 : ℕ) : ℝ) ≤
          2 / ((m + 3 : ℕ) : ℝ) + (2 / ((m + 3 : ℕ) : ℝ)) ^ 2 - (3 : ℝ) ^ (-(m + 3 : ℤ)) := by
      rw [hzpow]
      have hm1 : ((m + 1 : ℕ) : ℝ) = ((m + 3 : ℕ) : ℝ) - 2 := by push_cast; ring
      have hm2' : ((m + 2 : ℕ) : ℝ) = ((m : ℝ) + 2) := by push_cast; ring
      have hm3' : ((m + 3 : ℕ) : ℝ) = ((m : ℝ) + 3) := by push_cast; ring
      have hpow3_geR' : ((m : ℝ) + 3) ^ 2 * ((m : ℝ) + 2) ≤
          2 * (3 : ℝ) ^ (m + 3) * ((m : ℝ) + 1) := by
        simpa [hm3', hm2'] using hpow3_geR
      have hdiff_nonneg :
          0 ≤ (2 / ((m + 3 : ℕ) : ℝ) + (2 / ((m + 3 : ℕ) : ℝ)) ^ 2 - 1 / (3 : ℝ) ^ (m + 3)) -
            2 / ((m + 2 : ℕ) : ℝ) := by
        rw [hm3', hm2']
        have hident :
            (2 / ((m : ℝ) + 3) + (2 / ((m : ℝ) + 3)) ^ 2 - 1 / (3 : ℝ) ^ (m + 3)) -
              2 / ((m : ℝ) + 2) =
            (2 * (3 : ℝ) ^ (m + 3) * ((m : ℝ) + 1) -
              ((m : ℝ) + 3) ^ 2 * ((m : ℝ) + 2)) /
              (((m : ℝ) + 3) ^ 2 * ((m : ℝ) + 2) * (3 : ℝ) ^ (m + 3)) := by
          field_simp
          ring
        rw [hident]
        exact div_nonneg (sub_nonneg.mpr hpow3_geR') (by positivity)
      linarith
    have hz_eq : (-(m + 3 : ℤ) : ℤ) = -(↑(m + 2) + 1 : ℤ) := by omega
    rw [← hz_eq] at hA'dens
    linarith

/-- Base constant bound for Ellenberg–Gijswijt: `(117649 / 5625) ^ (1 / 3) < 2.756 < 3`. -/
theorem ellenbergGijswijt_base_lt :
    (117649 / 5625 : ℝ) ^ ((1 : ℝ) / 3) < (2756 / 1000 : ℝ) ∧
      (2756 / 1000 : ℝ) < 3 := by
  refine ⟨?_, by norm_num⟩
  have h1 : (117649 / 5625 : ℝ) < (2756 / 1000 : ℝ) ^ (3 : ℕ) := by norm_num
  have h1r : (117649 / 5625 : ℝ) < (2756 / 1000 : ℝ) ^ (3 : ℝ) := by
    simpa [Real.rpow_natCast] using h1
  have h2 := Real.rpow_lt_rpow (by positivity) h1r (by positivity : (0 : ℝ) < 1 / 3)
  rwa [← Real.rpow_mul (by positivity), show (3 : ℝ) * (1 / 3) = 1 by norm_num,
    Real.rpow_one] at h2

/-- **Croot–Lev–Pach–Ellenberg–Gijswijt exponential cap-set bound** in `Fin n → ZMod 3`:
every `3`-AP-free subset `A ⊆ Fin n → ZMod 3` satisfies
`#A ≤ 3 * ((117649 / 5625) ^ (1 / 3)) ^ n`. -/
theorem crootLevPach_ellenbergGijswijt_capSet_expBound {n : ℕ}
    {A : Finset (Fin n → ZMod 3)} (hA : ThreeAPFree (A : Set (Fin n → ZMod 3))) :
    (A.card : ℝ) ≤ 3 * ((117649 / 5625 : ℝ) ^ ((1 : ℝ) / 3)) ^ n := by
  have hcap : A.IsCapSet := by
    rw [Finset.isCapSet_iff_threeAPFree]
    intro x hx y hy z hz hxyz
    rw [two_nsmul] at hxyz
    exact ⟨hA hx hy hz hxyz, (hA.eq_right hx hy hz hxyz)⟩
  have hcard : (A.card : ℝ) ≤ 3 * (capSetMonomialCount n : ℝ) := by
    exact_mod_cast hcap.card_le_three_mul_capSetMonomialCount
  have hrat : (capSetMonomialCount n : ℝ) ^ 3 ≤ (117649 / 5625 : ℝ) ^ n := by
    have hq := capSetMonomialCount_pow_three_le n
    have hqr : (((capSetMonomialCount n : ℚ) ^ 3 : ℚ) : ℝ) ≤
        (((117649 / 5625 : ℚ) ^ n : ℚ) : ℝ) := Rat.cast_le.mpr hq
    simpa only [Rat.cast_pow, Rat.cast_natCast, Rat.cast_div, Rat.cast_ofNat] using hqr
  have hmon : (capSetMonomialCount n : ℝ) ≤ ((117649 / 5625 : ℝ) ^ ((1 : ℝ) / 3)) ^ n := by
    have hpow := Real.rpow_le_rpow (by positivity) hrat (by positivity : (0 : ℝ) ≤ 1 / 3)
    have hlhs : ((capSetMonomialCount n : ℝ) ^ 3) ^ ((1 : ℝ) / 3) =
        (capSetMonomialCount n : ℝ) := by
      rw [← Real.rpow_natCast (capSetMonomialCount n : ℝ) 3, ← Real.rpow_mul (by positivity)]
      norm_num
    have hrhs : ((117649 / 5625 : ℝ) ^ n) ^ ((1 : ℝ) / 3) =
        ((117649 / 5625 : ℝ) ^ ((1 : ℝ) / 3)) ^ n := by
      rw [← Real.rpow_natCast (117649 / 5625 : ℝ) n, ← Real.rpow_natCast _ n,
        ← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity), mul_comm]
    rw [hlhs, hrhs] at hpow
    exact hpow
  nlinarith

end CapSetFourier

/-! ### 4. Behrend's Spherical-Shell `3`-AP-Free Construction -/

section BehrendConstruction

private lemma threeAPFree_image_add_one {A : Finset ℕ} (hA : ThreeAPFree (A : Set ℕ)) :
    ThreeAPFree ((A.image (· + 1) : Finset ℕ) : Set ℕ) := by
  intro x hx y hy z hz habc
  rw [Finset.coe_image, Set.mem_image] at hx hy hz
  rcases hx with ⟨a, ha, rfl⟩
  rcases hy with ⟨b, hb, rfl⟩
  rcases hz with ⟨c, hc, rfl⟩
  have habc' : a + c = b + b := by omega
  rw [hA ha hb hc habc']

/-- **Behrend's explicit spherical-shell `3`-AP-free construction**: for any `n, d : ℕ` with
`1 ≤ d`, there exists `k ≤ n * (d - 1) ^ 2` such that the base-`(2 * d - 1)` digit image of
`Behrend.sphere n d k` shifted by `+1` lies in `Finset.Icc 1 ((2 * d - 1) ^ n)`, is `ThreeAPFree`,
and has cardinality at least `d ^ n / (n * (d - 1) ^ 2 + 1)`. -/
theorem behrend_explicitShell_threeAPFree {n d : ℕ} (hd : 1 ≤ d) :
    ∃ k ≤ n * (d - 1) ^ 2,
      let S := (Behrend.sphere n d k).image (fun x ↦ Behrend.map (2 * d - 1) x + 1)
      S ⊆ Finset.Icc 1 ((2 * d - 1) ^ n) ∧
      ThreeAPFree (S : Set ℕ) ∧
      (d ^ n : ℝ) / ((n * (d - 1) ^ 2 + 1 : ℕ) : ℝ) ≤ (S.card : ℝ) := by
  obtain ⟨k, hk_range, hk_card⟩ := Behrend.exists_large_sphere_aux n d
  have hk_le : k ≤ n * (d - 1) ^ 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk_range)
  refine ⟨k, hk_le, ?_⟩
  dsimp only
  let B := (Behrend.sphere n d k).image (Behrend.map (2 * d - 1))
  let S := B.image (· + 1)
  have hS_eq : (Behrend.sphere n d k).image (fun x ↦ Behrend.map (2 * d - 1) x + 1) = S := by
    dsimp [S, B]
    rw [Finset.image_image]
    rfl
  rw [hS_eq]
  have hlt : ∀ y ∈ B, y < (2 * d - 1) ^ n := fun y hy ↦ by
    rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
    have hx_box : x ∈ Behrend.box n d := Behrend.sphere_subset_box hx
    obtain ⟨d', hd'⟩ := Nat.exists_eq_add_of_le' hd
    have hmap_le : Behrend.map (2 * d - 1) x ≤ ∑ i : Fin n, (d - 1) * (2 * d - 1) ^ (i : ℕ) :=
      Behrend.map_le_of_mem_box hx_box
    have h2d : 2 * d - 1 = 2 * d' + 1 := by omega
    have hdsub : d - 1 = d' := by omega
    rw [h2d, hdsub] at hmap_le
    rw [h2d]
    exact hmap_le.trans_lt Behrend.sum_lt
  refine ⟨?_, ?_, ?_⟩
  · intro z hz
    rcases Finset.mem_image.mp hz with ⟨y, hy, rfl⟩
    exact Finset.mem_Icc.mpr ⟨by omega, hlt y hy⟩
  · exact threeAPFree_image_add_one Behrend.threeAPFree_image_sphere
  · have hS_card : S.card = B.card := Finset.card_image_of_injective B Nat.succ_injective
    have hB_card : B.card = (Behrend.sphere n d k).card := by
      refine Finset.card_image_of_injOn ?_
      have hsub : ((Behrend.sphere n d k : Finset (Fin n → ℕ)) : Set (Fin n → ℕ)) ⊆
          {x : Fin n → ℕ | ∀ i, x i < 2 * d - 1} := fun x hx i ↦ by
        have hi : x i < d := Behrend.mem_box.mp (Behrend.sphere_subset_box hx) i
        omega
      exact Behrend.map_injOn.mono hsub
    rw [hS_card, hB_card]
    simpa [Nat.cast_add, Nat.cast_mul, Nat.cast_pow] using hk_card

/-- **Behrend's lower bound on `3`-AP-free subsets of `{1, ..., N}`**: for every `N : ℕ`, there
exists a `3`-AP-free subset `A ⊆ Finset.Icc 1 N` with
`#A ≥ N * Real.exp (-4 * Real.sqrt (Real.log N))`. -/
theorem behrend_sphereConstruction_threeAPFree (N : ℕ) :
    ∃ A : Finset ℕ,
      A ⊆ Finset.Icc 1 N ∧
      ThreeAPFree (A : Set ℕ) ∧
      (N : ℝ) * Real.exp (-4 * Real.sqrt (Real.log N)) ≤ (A.card : ℝ) := by
  obtain ⟨t, ht_sub, ht_card, ht_3ap⟩ := rothNumberNat_spec N
  refine ⟨t.image (· + 1), ?_, threeAPFree_image_add_one ht_3ap, ?_⟩
  · intro z hz
    rcases Finset.mem_image.mp hz with ⟨x, hx, rfl⟩
    have hxN : x < N := Finset.mem_range.mp (ht_sub hx)
    exact Finset.mem_Icc.mpr ⟨by omega, hxN⟩
  · have hcard : (t.image (· + 1)).card = rothNumberNat N := by
      rw [Finset.card_image_of_injective t Nat.succ_injective, ht_card]
    rw [hcard]
    exact Behrend.roth_lower_bound

end BehrendConstruction

/-! ### 5. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

private lemma addEnergy_sidon_four :
    Finset.addEnergy ({0, 1, 3, 7} : Finset ℤ) ({0, 1, 3, 7} : Finset ℤ) = 28 := by
  rw [Finset.addEnergy_eq_sum_sq']
  decide

private lemma addEnergy_prog_eight :
    Finset.addEnergy (Finset.Icc (0 : ℤ) 7) (Finset.Icc (0 : ℤ) 7) = 344 := by
  let P : Finset ℤ := Finset.Icc (0 : ℤ) 7
  have hsum : P + P = Finset.Icc (0 : ℤ) 14 := by
    ext a
    simp only [Finset.mem_add, Finset.mem_Icc, P]
    constructor
    · rintro ⟨x, hx, y, hy, rfl⟩
      omega
    · intro ha
      by_cases ha7 : a ≤ 7
      · exact ⟨0, by omega, a, by omega, zero_add a⟩
      · exact ⟨a - 7, by omega, 7, by omega, sub_add_cancel a 7⟩
  have hconv : ∀ a : ℤ,
      #({xy ∈ P ×ˢ P | xy.1 + xy.2 = a}) = #(P.filter fun x ↦ a - x ∈ P) := fun a ↦ by
    refine Finset.card_bij (fun xy _ ↦ xy.1) ?_ ?_ ?_
    · intro xy hxy
      rcases Finset.mem_filter.mp hxy with ⟨hprod, heq⟩
      rcases Finset.mem_product.mp hprod with ⟨hx, hy⟩
      refine Finset.mem_filter.mpr ⟨hx, ?_⟩
      have heq' : a - xy.1 = xy.2 := by omega
      rwa [heq']
    · intro xy₁ hxy₁ xy₂ hxy₂ hfst
      rcases Finset.mem_filter.mp hxy₁ with ⟨_, heq₁⟩
      rcases Finset.mem_filter.mp hxy₂ with ⟨_, heq₂⟩
      exact Prod.ext hfst (by omega)
    · intro x hx
      rcases Finset.mem_filter.mp hx with ⟨hxP, haxP⟩
      refine ⟨(x, a - x), Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨hxP, haxP⟩, add_sub_cancel x a⟩, rfl⟩
  change Finset.addEnergy P P = 344
  rw [Finset.addEnergy_eq_sum_sq', hsum]
  rw [Finset.sum_congr rfl fun a _ ↦ congrArg (· ^ 2) (hconv a)]
  decide

/-- Positive and negative non-vacuity witnesses for Balog–Szemerédi–Gowers:
the progression `Icc 0 7` has maximal additive energy (`344` vs `8^4 / 15`), while the Sidon set
`{0, 1, 3, 7}` has minimal additive energy (`28`). -/
theorem bsg_arithProg_vs_sidon_witness :
    let P : Finset ℤ := Finset.Icc 0 7
    let S : Finset ℤ := {0, 1, 3, 7}
    (P.card : ℝ) ^ 4 / ((P + P).card : ℝ) ≤ (Finset.addEnergy P P : ℝ) ∧
      (Finset.addEnergy S S : ℕ) = 28 ∧
      (Finset.addEnergy P P : ℕ) = 344 :=
  ⟨additiveEnergy_ge_card_pow_four_div_doubling (Finset.Icc (0 : ℤ) 7),
    addEnergy_sidon_four, addEnergy_prog_eight⟩

/-- Positive non-vacuity witness for `ruzsa_freimanModel_boundedTorsion` in `Fin 3 → ZMod 3`. -/
theorem ruzsa_boundedTorsion_finThree_witness :
    let A : Finset (Fin 3 → ZMod 3) := {![0, 0, 0], ![1, 0, 0], ![0, 1, 0]}
    ∃ φ : (Fin 3 → ZMod 3) →ₗ[ZMod 3] (Fin 3 → ZMod 3),
      IsAddFreimanIso 1 (A : Set (Fin 3 → ZMod 3))
        ((A.image φ) : Set (Fin 3 → ZMod 3)) φ := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hle : #(1 • ({![0, 0, 0], ![1, 0, 0], ![0, 1, 0]} : Finset (Fin 3 → ZMod 3)) -
      1 • {![0, 0, 0], ![1, 0, 0], ![0, 1, 0]}) ≤ 3 ^ 3 := by
    have hsub := Finset.card_le_univ
      (1 • ({![0, 0, 0], ![1, 0, 0], ![0, 1, 0]} : Finset (Fin 3 → ZMod 3)) -
        1 • {![0, 0, 0], ![1, 0, 0], ![0, 1, 0]})
    simpa [Fintype.card_pi, ZMod.card] using hsub
  exact ruzsa_freimanModel_boundedTorsion (p := 3) (s := 1) (m := 3) le_rfl hle

/-- Positive and negative non-vacuity witnesses for `ThreeAPFree` and `Finset.IsCapSet` in
`Fin 2 → ZMod 3`: the unit square has size `4` and is `3`-AP-free, while the affine line
`{(0,0), (0,1), (0,2)}` contains a nontrivial `3`-AP. -/
theorem capSet_unitSquare_vs_line_witness :
    let U : Finset (Fin 2 → ZMod 3) := {![0, 0], ![0, 1], ![1, 0], ![1, 1]}
    let L : Finset (Fin 2 → ZMod 3) := {![0, 0], ![0, 1], ![0, 2]}
    ThreeAPFree (U : Set (Fin 2 → ZMod 3)) ∧ U.card = 4 ∧
      ¬ ThreeAPFree (L : Set (Fin 2 → ZMod 3)) := by
  have hU := Finset.isCapSet_finTwo_unitSquare
  have hL := Finset.not_isCapSet_finTwo_line
  refine ⟨?_, hU.2, ?_⟩
  · intro x hx y hy z hz hxyz
    rw [← two_nsmul] at hxyz
    exact ((Finset.isCapSet_iff_threeAPFree _).mp hU.1 x hx y hy z hz hxyz).1
  · intro h3
    apply hL
    rw [Finset.isCapSet_iff_threeAPFree]
    intro x hx y hy z hz hxyz
    rw [two_nsmul] at hxyz
    exact ⟨h3 hx hy hz hxyz, h3.eq_right hx hy hz hxyz⟩

/-- Positive non-vacuity witness for Behrend's construction in `Finset.Icc 1 16`:
the set `{1, 2, 4, 5}` is `3`-AP-free and has cardinality `4`. -/
theorem behrend_shell_sixteen_witness :
    let A : Finset ℕ := {1, 2, 4, 5}
    A ⊆ Finset.Icc 1 16 ∧
      ThreeAPFree (A : Set ℕ) ∧
      A.card = 4 := by
  refine ⟨by decide, ?_, by decide⟩
  intro a ha b hb c hc habc
  simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
    Set.mem_singleton_iff] at ha hb hc
  rcases ha with rfl | rfl | rfl | rfl <;>
    rcases hb with rfl | rfl | rfl | rfl <;>
    rcases hc with rfl | rfl | rfl | rfl <;> omega

end Witnesses

end Dynamics.LivsicOseledetsBSG
