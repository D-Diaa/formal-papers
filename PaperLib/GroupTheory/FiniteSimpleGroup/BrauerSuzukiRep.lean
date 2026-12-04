/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.GroupTheory.FiniteSimpleGroup.GlaubermanReduction
public import PaperLib.GroupTheory.SpecificGroups.Quaternion
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Trace
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import TauCeti.RepresentationTheory.CharacterTable.CentralCharacter

/-!
# Shared Representation and Class-Sum Tools for the Brauer-Suzuki Theorem

This module provides shared building blocks used by both cases of the Brauer-Suzuki theorem
(`BrauerSuzukiLarge` for $|P| \ge 16$ and `BrauerSuzukiSmall` for $P \cong Q_8$):

- `PraegerSocle.sum_coeff_character_sq_div_one_eq_zero`: the class-sum square identity
  $\sum_i a_i \chi_i(t)^2 / \chi_i(1) = 0$ for any class-table combination vanishing on odd-order
  elements.
- Explicit representations of generalized quaternion groups over `ZStarField`:
  `PraegerSocle.quatSignRep`, `PraegerSocle.quatTwoDimRep`, and `PraegerSocle.quatEightRep`.
- Elementary arithmetic and local-subgroup helpers (`geom_sum_zmod_eq_zero`, `quat_zmod_pow_neg`,
  `exists_unique_order_four_subgroup_of_isCyclic`, `sum_comp_surjective_hom`,
  `mem_normalizer_zpowers_of_conj`).
-/

public section

namespace PraegerSocle

open scoped BigOperators
open TauCeti

/-! ### 1. Shared Class-Sum Square Identity -/

/-- If $t \in P$ is an isolated involution and $\sum_i a_i \chi_i(g) = 0$ for every odd-order
element $g \in G$, then $\sum_i a_i \chi_i(t)^2 / \chi_i(1) = 0$. -/
theorem sum_coeff_character_sq_div_one_eq_zero {G : Type} [Group G] [Finite G]
    {P : Sylow 2 G} {t : G} (ht : IsIsolatedInvolution P t)
    [Invertible (Nat.card G : ZStarField)]
    (a : Fin (Nat.card (ConjClasses G)) → ZStarField)
    (hodd : ∀ g : G, Odd (orderOf g) →
      ∑ i, a i * TauCeti.irreducibleCharacter ZStarField i g = 0) :
    ∑ i, a i * (TauCeti.irreducibleCharacter ZStarField i t ^ 2 /
        TauCeti.irreducibleCharacter ZStarField i 1) = 0 := by
  let _ : Fintype G := Fintype.ofFinite G
  let _ : DecidableEq G := Classical.decEq G
  let C : ConjClasses G := ConjClasses.mk t
  have htC : t ∈ C.carrier := ConjClasses.mem_carrier_iff_mk_eq.mpr rfl
  have _ : Nonempty C.carrier := ⟨⟨t, htC⟩⟩
  have hC_ne : (Nat.card C.carrier : ZStarField) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.card_pos (α := C.carrier)).ne'
  have hdouble_zero :
      ∑ u : C.carrier, ∑ v : C.carrier,
        ∑ i, a i * TauCeti.irreducibleCharacter ZStarField i (u.1 * v.1) = 0 := by
    refine Finset.sum_eq_zero fun u _ ↦ Finset.sum_eq_zero fun v _ ↦ ?_
    apply hodd
    have hu_conj : IsConj t u.1 :=
      ConjClasses.mk_eq_mk_iff_isConj.mp (ConjClasses.mem_carrier_iff_mk_eq.mp u.2).symm
    have hv_conj : IsConj t v.1 :=
      ConjClasses.mk_eq_mk_iff_isConj.mp (ConjClasses.mem_carrier_iff_mk_eq.mp v.2).symm
    obtain ⟨g₁, hg₁⟩ := isConj_iff.mp hu_conj
    obtain ⟨g₂, hg₂⟩ := isConj_iff.mp hv_conj
    rw [← hg₁, ← hg₂]
    have hconj : g₂ * t * g₂⁻¹ = (g₂ * g₁⁻¹) * (g₁ * t * g₁⁻¹) * (g₂ * g₁⁻¹)⁻¹ := by group
    rw [hconj]
    exact (ht.conj g₁).odd_orderOf_mul_conj (g₂ * g₁⁻¹)
  have hterm : ∀ i : Fin (Nat.card (ConjClasses G)),
      ∑ u : C.carrier, ∑ v : C.carrier,
        TauCeti.irreducibleCharacter ZStarField i (u.1 * v.1) =
        (Nat.card C.carrier : ZStarField) ^ 2 *
          (TauCeti.irreducibleCharacter ZStarField i t ^ 2 /
            TauCeti.irreducibleCharacter ZStarField i 1) := by
    intro i
    let ρ := TauCeti.irreducibleRepresentation ZStarField i
    let K : Subalgebra.center ZStarField (MonoidAlgebra ZStarField G) :=
      TauCeti.classSumCenter C
    have hdeg_ne : ρ.character 1 ≠ 0 := by
      rw [TauCeti.character_irreducibleRepresentation, TauCeti.irreducibleCharacter_one]
      exact Nat.cast_ne_zero.mpr (TauCeti.characterDegree_pos ZStarField i).ne'
    have hLHS : LinearMap.trace ZStarField _ (ρ.asAlgebraHom ((K * K : _) : _)) =
        ∑ u : C.carrier, ∑ v : C.carrier,
          TauCeti.irreducibleCharacter ZStarField i (u.1 * v.1) := by
      rw [Subalgebra.coe_mul, map_mul, TauCeti.classSumCenter_coe,
        TauCeti.Representation.asAlgebraHom_classSum, Finset.sum_mul]
      simp_rw [Finset.mul_sum, map_sum, ← map_mul]
      refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
      rw [← TauCeti.character_irreducibleRepresentation]
      rfl
    have hRHS : LinearMap.trace ZStarField _ (ρ.asAlgebraHom ((K * K : _) : _)) =
        (Nat.card C.carrier : ZStarField) ^ 2 *
          (TauCeti.irreducibleCharacter ZStarField i t ^ 2 /
            TauCeti.irreducibleCharacter ZStarField i 1) := by
      rw [TauCeti.Representation.trace_asAlgebraHom_center ρ (K * K), map_mul,
        TauCeti.Representation.centralCharacter_classSumCenter ρ (rfl : ConjClasses.mk t = C)
          hdeg_ne,
        ← ρ.char_one, TauCeti.character_irreducibleRepresentation]
      have h1 : TauCeti.irreducibleCharacter ZStarField i 1 ≠ 0 := by
        rw [TauCeti.irreducibleCharacter_one]
        exact Nat.cast_ne_zero.mpr (TauCeti.characterDegree_pos ZStarField i).ne'
      change (Nat.card C.carrier : ZStarField) * _ / _ *
          ((Nat.card C.carrier : ZStarField) * _ / _) * _ = _
      field_simp [h1]
    exact hLHS.symm.trans hRHS
  have hswap :
      ∑ u : C.carrier, ∑ v : C.carrier,
        ∑ i, a i * TauCeti.irreducibleCharacter ZStarField i (u.1 * v.1) =
        (Nat.card C.carrier : ZStarField) ^ 2 *
          ∑ i, a i * (TauCeti.irreducibleCharacter ZStarField i t ^ 2 /
            TauCeti.irreducibleCharacter ZStarField i 1) := by
    calc ∑ u : C.carrier, ∑ v : C.carrier,
            ∑ i, a i * TauCeti.irreducibleCharacter ZStarField i (u.1 * v.1)
        = ∑ u : C.carrier, ∑ i, ∑ v : C.carrier,
            a i * TauCeti.irreducibleCharacter ZStarField i (u.1 * v.1) :=
          Finset.sum_congr rfl fun u _ ↦ Finset.sum_comm
      _ = ∑ i, ∑ u : C.carrier, ∑ v : C.carrier,
            a i * TauCeti.irreducibleCharacter ZStarField i (u.1 * v.1) := Finset.sum_comm
      _ = ∑ i, a i * ∑ u : C.carrier, ∑ v : C.carrier,
            TauCeti.irreducibleCharacter ZStarField i (u.1 * v.1) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          rw [Finset.mul_sum]
      _ = ∑ i, a i * ((Nat.card C.carrier : ZStarField) ^ 2 *
            (TauCeti.irreducibleCharacter ZStarField i t ^ 2 /
              TauCeti.irreducibleCharacter ZStarField i 1)) := by
          refine Finset.sum_congr rfl fun i _ ↦ by rw [hterm i]
      _ = (Nat.card C.carrier : ZStarField) ^ 2 *
            ∑ i, a i * (TauCeti.irreducibleCharacter ZStarField i t ^ 2 /
              TauCeti.irreducibleCharacter ZStarField i 1) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hswap] at hdouble_zero
  exact (mul_eq_zero.mp hdouble_zero).resolve_left (pow_ne_zero 2 hC_ne)

/-! ### 2. Explicit Representations of Generalized Quaternion Groups -/

/-- Geometric sum over `ZMod (2 * n)` vanishes for any non-trivial $(2n)$-th root of unity. -/
theorem geom_sum_zmod_eq_zero {n : ℕ} [NeZero (2 * n)] {z : ZStarField}
    (hz1 : z ≠ 1) (hzn : z ^ (2 * n) = 1) :
    ∑ i : ZMod (2 * n), z ^ i.val = 0 := by
  have hmul : (z - 1) * ∑ i : ZMod (2 * n), z ^ i.val = 0 := by
    have hbij : ∑ i : ZMod (2 * n), z ^ i.val = ∑ k ∈ Finset.range (2 * n), z ^ k := by
      refine Finset.sum_bij (fun i _ ↦ i.val) (fun i _ ↦ Finset.mem_range.mpr i.val_lt)
        (fun i₁ _ i₂ _ h ↦ ZMod.val_injective (2 * n) h)
        (fun k hk ↦ ⟨(k : ZMod (2 * n)), Finset.mem_univ _,
          ZMod.val_natCast_of_lt (Finset.mem_range.mp hk)⟩)
        (fun _ _ ↦ rfl)
    rw [hbij, mul_comm, geom_sum_mul, hzn, sub_self]
  exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hz1)

/-- For an $n$-th root of unity $\omega$ ($n \ne 0$),
$\omega^{(-i).\mathrm{val}} = (\omega^{-1})^{i.\mathrm{val}}$ in `ZMod (2 * n)`. -/
theorem quat_zmod_pow_neg {n : ℕ} (hn : n ≠ 0) {ω : ZStarField} (hωn : ω ^ n = 1)
    (i : ZMod (2 * n)) : ω ^ (-i).val = (ω⁻¹) ^ i.val := by
  let _ : NeZero (2 * n) := ⟨by omega⟩
  have hsum : ((i.val + (-i).val : ℕ) : ZMod (2 * n)) = 0 := by
    push_cast
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, add_neg_cancel]
  have hdvd : 2 * n ∣ i.val + (-i).val := (ZMod.natCast_eq_zero_iff _ _).mp hsum
  obtain ⟨q, hq⟩ := dvd_trans (dvd_mul_left n 2) hdvd
  have hprod : ω ^ i.val * ω ^ (-i).val = 1 := by
    rw [← pow_add, hq, pow_mul, hωn, one_pow]
  rw [inv_pow]
  exact eq_inv_of_mul_eq_one_right hprod

private noncomputable def quatSignHom (n : ℕ) : QuaternionGroup n →* ZStarFieldˣ :=
  let c : ZStarFieldˣ := 1
  let x : ZStarFieldˣ := Units.mk (-1) (-1) (by norm_num) (by norm_num)
  have hc : c ^ (2 * n) = 1 := one_pow _
  have hx : x ^ 2 = c ^ n := Units.ext (by change (-1 : ZStarField) ^ 2 = 1 ^ n; norm_num)
  have hconj : x * c * x⁻¹ = c⁻¹ := by simp [c]
  QuaternionGroup.liftHom (n := n) hc hx hconj

/-- The 1-dimensional sign representation of `QuaternionGroup n`, with kernel the rotations. -/
noncomputable def quatSignRep (n : ℕ) :
    Representation ZStarField (QuaternionGroup n) ZStarField where
  toFun g := ((quatSignHom n g : ZStarFieldˣ) : ZStarField) • LinearMap.id
  map_one' := by ext; simp
  map_mul' g h := by ext; simp [map_mul, mul_comm]

/-- The sign character evaluates to `1` on rotations `a i`. -/
@[simp]
theorem quatSignRep_character_a (n : ℕ) (i : ZMod (2 * n)) :
    (quatSignRep n).character (QuaternionGroup.a i) = 1 := by
  rw [Representation.character]
  change LinearMap.trace ZStarField ZStarField
    (((quatSignHom n (QuaternionGroup.a i) : ZStarFieldˣ) : ZStarField) • LinearMap.id) = 1
  have hval : ((quatSignHom n (QuaternionGroup.a i) : ZStarFieldˣ) : ZStarField) = 1 := by
    unfold quatSignHom
    rw [QuaternionGroup.liftHom_a, one_zpow]; rfl
  rw [hval, map_smul, LinearMap.trace_id, Module.finrank_self, Nat.cast_one, smul_eq_mul, mul_one]

/-- The sign character evaluates to `-1` on non-rotations `xa i`. -/
@[simp]
theorem quatSignRep_character_xa (n : ℕ) (i : ZMod (2 * n)) :
    (quatSignRep n).character (QuaternionGroup.xa i) = -1 := by
  rw [Representation.character]
  change LinearMap.trace ZStarField ZStarField
    (((quatSignHom n (QuaternionGroup.xa i) : ZStarFieldˣ) : ZStarField) • LinearMap.id) = -1
  have hval : ((quatSignHom n (QuaternionGroup.xa i) : ZStarFieldˣ) : ZStarField) = -1 := by
    unfold quatSignHom
    rw [QuaternionGroup.liftHom_xa, one_zpow, mul_one]
  rw [hval, map_smul, LinearMap.trace_id, Module.finrank_self, Nat.cast_one, smul_eq_mul, mul_one]

private noncomputable def diagUnit (ω : ZStarField) (hω : ω ≠ 0) :
    (Matrix (Fin 2) (Fin 2) ZStarField)ˣ where
  val := !![ω, 0; 0, ω⁻¹]
  inv := !![ω⁻¹, 0; 0, ω]
  val_inv := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, hω]
  inv_val := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, hω]

private noncomputable def swapUnit : (Matrix (Fin 2) (Fin 2) ZStarField)ˣ where
  val := !![0, 1; 1, 0]
  inv := !![0, 1; 1, 0]
  val_inv := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  inv_val := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

private lemma diagUnit_pow (ω : ZStarField) (hω : ω ≠ 0) (k : ℕ) :
    ((diagUnit ω hω ^ k : (Matrix (Fin 2) (Fin 2) ZStarField)ˣ) :
      Matrix (Fin 2) (Fin 2) ZStarField) = !![ω ^ k, 0; 0, (ω⁻¹) ^ k] := by
  induction k with
  | zero =>
    ext i j; fin_cases i <;> fin_cases j <;> simp
  | succ k ih =>
    rw [pow_succ, Units.val_mul, ih]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [diagUnit, Matrix.mul_apply, Fin.sum_univ_two, pow_succ]

private lemma diagUnit_zpow (ω : ZStarField) (hω : ω ≠ 0) (z : ℤ) :
    ((diagUnit ω hω ^ z : (Matrix (Fin 2) (Fin 2) ZStarField)ˣ) :
      Matrix (Fin 2) (Fin 2) ZStarField) = !![ω ^ z, 0; 0, (ω⁻¹) ^ z] := by
  cases z with
  | ofNat k =>
    simpa [zpow_natCast] using diagUnit_pow ω hω k
  | negSucc k =>
    have hinv : ((diagUnit ω hω ^ (k + 1))⁻¹ : (Matrix (Fin 2) (Fin 2) ZStarField)ˣ).val =
        !![(ω ^ (k + 1))⁻¹, 0; 0, ((ω⁻¹) ^ (k + 1))⁻¹] := by
      have hmul : (diagUnit ω hω ^ (k + 1)).val *
          !![(ω ^ (k + 1))⁻¹, 0; 0, ((ω⁻¹) ^ (k + 1))⁻¹] = 1 := by
        rw [diagUnit_pow]
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, Fin.sum_univ_two, pow_ne_zero _ hω]
      have h1 : (diagUnit ω hω ^ (k + 1))⁻¹.val *
          ((diagUnit ω hω ^ (k + 1)).val *
            !![(ω ^ (k + 1))⁻¹, 0; 0, ((ω⁻¹) ^ (k + 1))⁻¹]) =
          (diagUnit ω hω ^ (k + 1))⁻¹.val := by rw [hmul, mul_one]
      rw [← Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul] at h1
      exact h1.symm
    rw [zpow_negSucc, hinv]
    simp [zpow_negSucc]

private noncomputable def quatTwoDimHom {n : ℕ} (hn : n ≠ 0) {ω : ZStarField}
    (hω : IsPrimitiveRoot ω n) :
    QuaternionGroup n →* (Matrix (Fin 2) (Fin 2) ZStarField)ˣ :=
  have hω_ne : ω ≠ 0 := hω.ne_zero hn
  let c := diagUnit ω hω_ne
  let x := swapUnit
  have hcn : c ^ n = 1 := Units.ext <| by
    rw [diagUnit_pow, hω.pow_eq_one, inv_pow, hω.pow_eq_one, inv_one]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hc : c ^ (2 * n) = 1 := by rw [mul_comm, pow_mul, hcn, one_pow]
  have hx : x ^ 2 = c ^ n := Units.ext <| by
    rw [hcn, Units.val_pow_eq_pow_val, sq]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [x, swapUnit, Matrix.mul_apply, Fin.sum_univ_two]
  have hconj : x * c * x⁻¹ = c⁻¹ := Units.ext <| by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [x, c, swapUnit, diagUnit, Matrix.mul_apply, Fin.sum_univ_two]
  QuaternionGroup.liftHom (n := n) hc hx hconj

/-- The 2-dimensional representation of `QuaternionGroup n` inflated from the dihedral quotient
using a primitive $n$-th root of unity $\omega$. -/
noncomputable def quatTwoDimRep {n : ℕ} (hn : n ≠ 0) {ω : ZStarField}
    (hω : IsPrimitiveRoot ω n) :
    Representation ZStarField (QuaternionGroup n) (Fin 2 → ZStarField) :=
  Matrix.toLinAlgEquiv'.toMonoidHom.comp ((Units.coeHom _).comp (quatTwoDimHom hn hω))

/-- Trace of `quatTwoDimRep` on rotations `a i`. -/
theorem quatTwoDimRep_character_a {n : ℕ} (hn : n ≠ 0) {ω : ZStarField}
    (hω : IsPrimitiveRoot ω n) (i : ZMod (2 * n)) :
    (quatTwoDimRep hn hω).character (QuaternionGroup.a i) = ω ^ i.val + (ω⁻¹) ^ i.val := by
  let _ : NeZero (2 * n) := ⟨by omega⟩
  rw [Representation.character, quatTwoDimRep]
  change LinearMap.trace ZStarField (Fin 2 → ZStarField)
    (Matrix.toLin' (quatTwoDimHom hn hω (QuaternionGroup.a i)).val) = _
  rw [Matrix.trace_toLin'_eq]
  unfold quatTwoDimHom
  rw [QuaternionGroup.liftHom_a, diagUnit_zpow]
  have hcast : (ZMod.cast i : ℤ) = (i.val : ℤ) := ZMod.cast_eq_val i
  rw [hcast, zpow_natCast, zpow_natCast]
  simp [Matrix.trace, Fin.sum_univ_two]

/-- Trace of `quatTwoDimRep` on non-rotations `xa i`. -/
@[simp]
theorem quatTwoDimRep_character_xa {n : ℕ} (hn : n ≠ 0) {ω : ZStarField}
    (hω : IsPrimitiveRoot ω n) (i : ZMod (2 * n)) :
    (quatTwoDimRep hn hω).character (QuaternionGroup.xa i) = 0 := by
  rw [Representation.character, quatTwoDimRep]
  change LinearMap.trace ZStarField (Fin 2 → ZStarField)
    (Matrix.toLin' (quatTwoDimHom hn hω (QuaternionGroup.xa i)).val) = 0
  rw [Matrix.trace_toLin'_eq]
  unfold quatTwoDimHom
  rw [QuaternionGroup.liftHom_xa, Units.val_mul, diagUnit_zpow]
  simp [swapUnit, Matrix.trace, Fin.sum_univ_two]

private noncomputable def skewUnit : (Matrix (Fin 2) (Fin 2) ZStarField)ˣ where
  val := !![0, -1; 1, 0]
  inv := !![0, 1; -1, 0]
  val_inv := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  inv_val := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

private noncomputable def quatEightHom {ι : ZStarField} (hι : IsPrimitiveRoot ι 4) :
    QuaternionGroup 2 →* (Matrix (Fin 2) (Fin 2) ZStarField)ˣ :=
  have hι_ne : ι ≠ 0 := hι.ne_zero (by norm_num)
  have hι2 : ι ^ 2 = -1 := by
    have h4 : ι ^ 4 = 1 := hι.pow_eq_one
    have hne : ι ^ 2 ≠ 1 := fun h1 ↦ by
      have hdvd : 4 ∣ 2 := hι.dvd_of_pow_eq_one 2 h1
      omega
    have hfac : (ι ^ 2 - 1) * (ι ^ 2 + 1) = 0 := by
      calc (ι ^ 2 - 1) * (ι ^ 2 + 1) = ι ^ 4 - 1 := by ring
        _ = 0 := by rw [h4, sub_self]
    exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hne))
  have hι_inv : ι⁻¹ = -ι := (eq_inv_of_mul_eq_one_right (by
    calc ι * (-ι) = -(ι ^ 2) := by ring
      _ = 1 := by rw [hι2, neg_neg])).symm
  let c := diagUnit ι hι_ne
  let x := skewUnit
  have hc2 : (c ^ 2).val = !![-1, 0; 0, -1] := by
    rw [diagUnit_pow, hι2, hι_inv, neg_sq, hι2]
  have hc4 : c ^ (2 * 2) = 1 := Units.ext <| by
    rw [show 2 * 2 = 4 by norm_num, diagUnit_pow, hι.pow_eq_one, inv_pow, hι.pow_eq_one, inv_one]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hx2 : x ^ 2 = c ^ 2 := Units.ext <| by
    rw [hc2, Units.val_pow_eq_pow_val, sq]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [x, skewUnit, Matrix.mul_apply, Fin.sum_univ_two]
  have hconj : x * c * x⁻¹ = c⁻¹ := Units.ext <| by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [x, c, skewUnit, diagUnit, Matrix.mul_apply, Fin.sum_univ_two]
  QuaternionGroup.liftHom (n := 2) hc4 hx2 hconj

/-- The faithful 2-dimensional representation of `QuaternionGroup 2` ($Q_8$) over `ZStarField`,
built from a primitive $4$-th root of unity $\iota$ ($\iota^2 = -1$). -/
noncomputable def quatEightRep {ι : ZStarField} (hι : IsPrimitiveRoot ι 4) :
    Representation ZStarField (QuaternionGroup 2) (Fin 2 → ZStarField) :=
  Matrix.toLinAlgEquiv'.toMonoidHom.comp ((Units.coeHom _).comp (quatEightHom hι))

/-- Trace of `quatEightRep` on rotations `a i` of $Q_8$. -/
theorem quatEightRep_character_a {ι : ZStarField} (hι : IsPrimitiveRoot ι 4) (i : ZMod 4) :
    (quatEightRep hι).character (QuaternionGroup.a i) = ι ^ i.val + (ι⁻¹) ^ i.val := by
  rw [Representation.character, quatEightRep]
  change LinearMap.trace ZStarField (Fin 2 → ZStarField)
    (Matrix.toLin' (quatEightHom hι (QuaternionGroup.a i)).val) = _
  rw [Matrix.trace_toLin'_eq]
  unfold quatEightHom
  rw [QuaternionGroup.liftHom_a, diagUnit_zpow]
  have hcast : (ZMod.cast i : ℤ) = (i.val : ℤ) := ZMod.cast_eq_val i
  rw [hcast, zpow_natCast, zpow_natCast]
  simp [Matrix.trace, Fin.sum_univ_two]

/-- Trace of `quatEightRep` on non-rotations `xa i` of $Q_8$. -/
@[simp]
theorem quatEightRep_character_xa {ι : ZStarField} (hι : IsPrimitiveRoot ι 4) (i : ZMod 4) :
    (quatEightRep hι).character (QuaternionGroup.xa i) = 0 := by
  rw [Representation.character, quatEightRep]
  change LinearMap.trace ZStarField (Fin 2 → ZStarField)
    (Matrix.toLin' (quatEightHom hι (QuaternionGroup.xa i)).val) = 0
  rw [Matrix.trace_toLin'_eq]
  unfold quatEightHom
  rw [QuaternionGroup.liftHom_xa, Units.val_mul, diagUnit_zpow]
  simp [skewUnit, Matrix.trace, Fin.sum_univ_two]

/-! ### 3. Local-Subgroup and Summing Helpers -/

/-- Any two elements of order $4$ in a finite cyclic group are equal or inverse to each other. -/
theorem exists_unique_order_four_subgroup_of_isCyclic {H : Type*} [Group H] [Finite H]
    (hcyc : IsCyclic H) {x u : H} (hx : orderOf x = 4) (hu : orderOf u = 4) :
    u = x ∨ u = x⁻¹ := by
  obtain ⟨g, hg⟩ := hcyc
  obtain ⟨a, ha⟩ := hg x
  obtain ⟨b, hb⟩ := hg u
  dsimp only at ha hb
  have hpos : 0 < orderOf g := orderOf_pos g
  have hax : x = g ^ (a % (orderOf g : ℤ)).toNat := by
    rw [← ha, ← zpow_mod_orderOf, ← zpow_natCast, Int.toNat_of_nonneg
      (Int.emod_nonneg a (Nat.cast_ne_zero.mpr hpos.ne'))]
  have hbu : u = g ^ (b % (orderOf g : ℤ)).toNat := by
    rw [← hb, ← zpow_mod_orderOf, ← zpow_natCast, Int.toNat_of_nonneg
      (Int.emod_nonneg b (Nat.cast_ne_zero.mpr hpos.ne'))]
  set r := (a % (orderOf g : ℤ)).toNat
  set s := (b % (orderOf g : ℤ)).toNat
  have h4dvd : 4 ∣ orderOf g := by
    rw [← hx, hax]
    exact orderOf_pow_dvd r
  obtain ⟨d, hd⟩ := h4dvd
  have hd_pos : 0 < d := by omega
  have hord_r : orderOf g / Nat.gcd (orderOf g) r = 4 := by
    rw [← orderOf_pow, ← hax, hx]
  have hord_s : orderOf g / Nat.gcd (orderOf g) s = 4 := by
    rw [← orderOf_pow, ← hbu, hu]
  have hgcd_r : Nat.gcd (orderOf g) r = d := by
    have hmul := Nat.div_mul_cancel (Nat.gcd_dvd_left (orderOf g) r)
    rw [hord_r] at hmul
    omega
  have hgcd_s : Nat.gcd (orderOf g) s = d := by
    have hmul := Nat.div_mul_cancel (Nat.gcd_dvd_left (orderOf g) s)
    rw [hord_s] at hmul
    omega
  obtain ⟨p, hp⟩ : d ∣ r := hgcd_r ▸ Nat.gcd_dvd_right (orderOf g) r
  obtain ⟨q, hq⟩ : d ∣ s := hgcd_s ▸ Nat.gcd_dvd_right (orderOf g) s
  have hp_odd : p % 2 = 1 := by
    by_contra h
    have h2 : 2 ∣ p := by omega
    obtain ⟨p', rfl⟩ := h2
    have h2d : 2 * d ∣ Nat.gcd (orderOf g) r := Nat.dvd_gcd
      (by rw [hd]; exact ⟨2, by ring⟩) (by rw [hp]; exact ⟨p', by ring⟩)
    rw [hgcd_r] at h2d
    exact absurd (Nat.le_of_dvd hd_pos h2d) (by omega)
  have hq_odd : q % 2 = 1 := by
    by_contra h
    have h2 : 2 ∣ q := by omega
    obtain ⟨q', rfl⟩ := h2
    have h2d : 2 * d ∣ Nat.gcd (orderOf g) s := Nat.dvd_gcd
      (by rw [hd]; exact ⟨2, by ring⟩) (by rw [hq]; exact ⟨q', by ring⟩)
    rw [hgcd_s] at h2d
    exact absurd (Nat.le_of_dvd hd_pos h2d) (by omega)
  set y : H := g ^ d
  have hy4 : y ^ 4 = 1 := by rw [← pow_mul, mul_comm d 4, ← hd, pow_orderOf_eq_one]
  have hpow_y : ∀ k : ℕ, k % 2 = 1 → y ^ k = y ∨ y ^ k = y⁻¹ := fun k hk ↦ by
    have hmod : k % 4 = 1 ∨ k % 4 = 3 := by omega
    have h4 : y ^ k = y ^ (k % 4) := by
      conv_lhs => rw [← Nat.div_add_mod k 4]
      rw [pow_add, pow_mul, hy4, one_pow, one_mul]
    rcases hmod with h1 | h3
    · left; rw [h4, h1, pow_one]
    · right
      rw [h4, h3]
      refine eq_inv_of_mul_eq_one_left ?_
      rw [← pow_succ, show 3 + 1 = 4 by norm_num, hy4]
  have hx_y : x = y ∨ x = y⁻¹ := by
    rw [hax, hp, pow_mul]
    exact hpow_y p hp_odd
  have hu_y : u = y ∨ u = y⁻¹ := by
    rw [hbu, hq, pow_mul]
    exact hpow_y q hq_odd
  rcases hx_y with rfl | rfl <;> rcases hu_y with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl
  · exact Or.inr (inv_inv y).symm
  · exact Or.inl rfl

/-- Averaging a function pulled back along a surjective group homomorphism equals averaging on
the quotient. -/
theorem sum_comp_surjective_hom {N Q : Type*} [Group N] [Group Q] [Fintype N] [Fintype Q]
    (π : N →* Q) (hπ : Function.Surjective π) (f : Q → ZStarField) :
    (Nat.card N : ZStarField)⁻¹ * ∑ y : N, f (π y) =
      (Nat.card Q : ZStarField)⁻¹ * ∑ q : Q, f q := by
  let _ : DecidableEq Q := Classical.decEq Q
  have hcardN : Nat.card N = Nat.card π.ker * Nat.card Q := by
    have h1 := Subgroup.card_mul_index π.ker
    have h2 : π.ker.index = Nat.card (N ⧸ π.ker) := rfl
    have h3 : Nat.card (N ⧸ π.ker) = Nat.card Q :=
      Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective π hπ).toEquiv
    rw [← h1, h2, h3]
  have hfiber : ∀ q : Q, (Finset.univ.filter (fun y : N ↦ π y = q)).card = Nat.card π.ker := by
    intro q
    obtain ⟨y₀, rfl⟩ := hπ q
    have hcard_ker : Nat.card π.ker = Fintype.card π.ker := Nat.card_eq_fintype_card
    rw [hcard_ker]
    refine Finset.card_bij (fun y hy ↦ ⟨y₀⁻¹ * y, by
        rw [MonoidHom.mem_ker, map_mul, map_inv, (Finset.mem_filter.mp hy).2, inv_mul_cancel]⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun y₁ _ y₂ _ h ↦ mul_left_cancel (congrArg Subtype.val h))
      (fun k _ ↦ ⟨y₀ * k.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [map_mul, (MonoidHom.mem_ker.mp k.2), mul_one]⟩,
        Subtype.ext (by group)⟩)
  have hsum : ∑ y : N, f (π y) = (Nat.card π.ker : ZStarField) * ∑ q : Q, f q := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := π) (t := Finset.univ)
      (fun _ _ ↦ Finset.mem_univ _)]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    have hconst : ∑ y ∈ Finset.univ.filter (fun y : N ↦ π y = q), f (π y) =
        ∑ _y ∈ Finset.univ.filter (fun y : N ↦ π y = q), f q :=
      Finset.sum_congr rfl fun y hy ↦ by rw [(Finset.mem_filter.mp hy).2]
    rw [hconst, Finset.sum_const, hfiber q, nsmul_eq_mul]
  have hker_ne : (Nat.card π.ker : ZStarField) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.card_pos (α := π.ker)).ne'
  have hQ_ne : (Nat.card Q : ZStarField) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.card_pos (α := Q)).ne'
  rw [hsum, hcardN, Nat.cast_mul]
  field_simp [hker_ne, hQ_ne]

/-- If $w x w^{-1} \in \{x, x^{-1}\}$, then $w \in N_G(\langle x \rangle)$. -/
theorem mem_normalizer_zpowers_of_conj {G : Type*} [Group G] {w x : G}
    (h : w * x * w⁻¹ = x ∨ w * x * w⁻¹ = x⁻¹) :
    w ∈ Subgroup.normalizer (Subgroup.zpowers x) := by
  rw [Subgroup.mem_normalizer_iff]
  intro z
  rcases h with hwx | hwx
  · have hinv : w⁻¹ * x * w = x := by
      calc w⁻¹ * x * w = w⁻¹ * (w * x * w⁻¹) * w := by rw [hwx]
        _ = x := by group
    constructor <;> intro hz
    · obtain ⟨r, rfl⟩ := Subgroup.mem_zpowers_iff.mp hz
      have : w * x ^ r * w⁻¹ = (w * x * w⁻¹) ^ r := by simp
      rw [this, hwx]; exact Subgroup.mem_zpowers_iff.mpr ⟨r, rfl⟩
    · obtain ⟨r, hr⟩ := Subgroup.mem_zpowers_iff.mp hz
      have hzr : z = (w⁻¹ * x * w) ^ r := by
        calc z = w⁻¹ * (w * z * w⁻¹) * w := by group
          _ = w⁻¹ * x ^ r * w := by rw [← hr]
          _ = (w⁻¹ * x * w) ^ r := by
            simpa [MulAut.conj_apply] using map_zpow (MulAut.conj w⁻¹) x r
      rw [hzr, hinv]; exact Subgroup.mem_zpowers_iff.mpr ⟨r, rfl⟩
  · have hinv : w⁻¹ * x * w = x⁻¹ := by
      have h1 : w * x⁻¹ * w⁻¹ = x := by
        calc w * x⁻¹ * w⁻¹ = (w * x * w⁻¹)⁻¹ := by group
          _ = x := by rw [hwx, inv_inv]
      calc w⁻¹ * x * w = w⁻¹ * (w * x⁻¹ * w⁻¹) * w := by rw [h1]
        _ = x⁻¹ := by group
    constructor <;> intro hz
    · obtain ⟨r, rfl⟩ := Subgroup.mem_zpowers_iff.mp hz
      have : w * x ^ r * w⁻¹ = (w * x * w⁻¹) ^ r := by simp
      rw [this, hwx, inv_zpow]; exact Subgroup.mem_zpowers_iff.mpr ⟨-r, by rw [zpow_neg]⟩
    · obtain ⟨r, hr⟩ := Subgroup.mem_zpowers_iff.mp hz
      have hzr : z = (w⁻¹ * x * w) ^ r := by
        calc z = w⁻¹ * (w * z * w⁻¹) * w := by group
          _ = w⁻¹ * x ^ r * w := by rw [← hr]
          _ = (w⁻¹ * x * w) ^ r := by
            simpa [MulAut.conj_apply] using map_zpow (MulAut.conj w⁻¹) x r
      rw [hzr, hinv, inv_zpow]; exact Subgroup.mem_zpowers_iff.mpr ⟨-r, by rw [zpow_neg]⟩

end PraegerSocle
