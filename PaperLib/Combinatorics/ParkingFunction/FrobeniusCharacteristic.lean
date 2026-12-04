module

public import PaperLib.Combinatorics.ParkingFunction.Basic
public import PaperLib.RepresentationTheory.Symmetric.OuterInduction
public import PaperLib.Combinatorics.Analytic.LagrangeInversion
public import PaperLib.Combinatorics.SymmetricFunction.BiAlphabet
public import PaperLib.Combinatorics.SymmetricFunction.DualCauchy
public import PaperLib.Combinatorics.SymmetricFunction.Jack.ThomaBase
public import Mathlib.RepresentationTheory.Character

import Mathlib.Data.ZMod.Basic
import TauCeti.GroupTheory.Perm.Partition
import TauCeti.RepresentationTheory.Symmetric.ClassSize
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Frobenius Characteristic of the Parking Function Representation

This module constructs the permutation representation `Combinatorics.parkingRep` of the symmetric
group `Equiv.Perm (Fin n)` on the parking functions of length `n`, computes its character via
Pollak's circular shift on `ZMod (n + 1)`, and establishes the Frobenius characteristic formula
`PF_n`, its Lagrange inversion generating series identity, and its expansion in the complete
homogeneous symmetric function basis.

## Main declarations

* `Combinatorics.parkingRep`, `Combinatorics.parkingFDRep`,
  `Combinatorics.parkingClassFunction`: the permutation representation on `parkingFunctions n`
  over a field `k`, its bundled finite-dimensional representation, and its complex class function.
* `Combinatorics.card_filter_parkingFunctions_comp_eq`, `Combinatorics.character_parkingRep`,
  `Combinatorics.character_parkingFDRep`, `Combinatorics.parkingClassFunction_apply`,
  `Combinatorics.finrank_parkingFDRep`: fixed-point enumeration
  `#{x ∈ PF_n | x ∘ σ⁻¹ = x} = (n + 1) ^ (ℓ(σ) - 1)`, character formula, and dimension
  `(n + 1) ^ (n - 1)`.
* `Combinatorics.parkingFrobeniusDeg`, `Combinatorics.parkingFrobenius`,
  `Combinatorics.stableFrobeniusCharacteristic_parkingClassFunction`: the symmetric function
  `PF_n = ∑_{μ ⊢ n} (n + 1)^{ℓ(μ) - 1} z_μ⁻¹ p_μ` and identification with the stable
  Frobenius characteristic of `parkingClassFunction n`.
* `Combinatorics.lagrangeParam_seriesH_eq`,
  `Combinatorics.parkingFrobenius_eq_coeff_lagrangeSeries`,
  `Combinatorics.parkingFrobeniusSeries`,
  `Combinatorics.parkingFrobeniusSeries_eq_lagrangeSeries`: Lagrange inversion formula and
  generating-series functional equations for `∑_{n ≥ 0} PF_n t^{n+1}`.
* `Combinatorics.parkingFrobenius_eq_sum_stableHsymmPart`: complete homogeneous basis expansion
  `PF_n = ∑_{μ ⊢ n} ((n)_{ℓ(μ)-1} / ∏_i m_i(μ)!) h_μ` for `1 ≤ n`.
-/

namespace Combinatorics

open TauCeti DirectSum Finset

/-! ### Permutation representation on parking functions and fixed-point character -/

section PermutationRepresentation

/-- The left permutation representation of `Equiv.Perm (Fin n)` on `k`-valued functions on
`parkingFunctions n`, induced by `(σ • x) i = x (σ⁻¹ i)` via `(σ • f) x = f (x ∘ σ)`. -/
public def parkingRep (k : Type*) [Field k] (n : ℕ) :
    Representation k (Equiv.Perm (Fin n))
      ({x : Fin n → Fin n // x ∈ parkingFunctions n} → k) where
  toFun σ :=
    { toFun := fun f x ↦ f ⟨x.1 ∘ ⇑σ,
        mem_parkingFunctions.mpr ((isParkingFunction_comp_equiv x.1 σ).mpr
          (mem_parkingFunctions.mp x.2))⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  map_one' := by ext f x; rfl
  map_mul' _ _ := by ext f x; rfl

/-- Definitional unfolding of `Combinatorics.parkingRep`. -/
public theorem parkingRep_def (k : Type*) [Field k] (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    parkingRep k n σ =
      { toFun := fun f x ↦ f ⟨x.1 ∘ ⇑σ,
          mem_parkingFunctions.mpr ((isParkingFunction_comp_equiv x.1 σ).mpr
            (mem_parkingFunctions.mp x.2))⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl } :=
  (rfl)

/-- Pointwise evaluation of `Combinatorics.parkingRep`. -/
@[simp, grind =]
public theorem parkingRep_apply (k : Type*) [Field k] (n : ℕ) (σ : Equiv.Perm (Fin n))
    (f : {x : Fin n → Fin n // x ∈ parkingFunctions n} → k)
    (x : {x : Fin n → Fin n // x ∈ parkingFunctions n}) :
    parkingRep k n σ f x =
      f ⟨x.1 ∘ ⇑σ,
        mem_parkingFunctions.mpr ((isParkingFunction_comp_equiv x.1 σ).mpr
          (mem_parkingFunctions.mp x.2))⟩ :=
  (rfl)

/-- The bundled finite-dimensional representation of `Equiv.Perm (Fin n)` on `parkingFunctions n`
over any field `k`. -/
public noncomputable def parkingFDRep (k : Type*) [Field k] (n : ℕ) :
    FDRep k (Equiv.Perm (Fin n)) :=
  FDRep.of (parkingRep k n)

/-- Definitional unfolding of `Combinatorics.parkingFDRep`. -/
public theorem parkingFDRep_def (k : Type*) [Field k] (n : ℕ) :
    parkingFDRep k n = FDRep.of (parkingRep k n) :=
  (rfl)

/-- The complex class function of the parking function permutation representation. -/
public noncomputable def parkingClassFunction (n : ℕ) :
    TauCeti.ClassFunction ℂ (Equiv.Perm (Fin n)) :=
  TauCeti.ClassFunction.ofFDRep (parkingFDRep ℂ n)

/-- Definitional unfolding of `Combinatorics.parkingClassFunction`. -/
public theorem parkingClassFunction_def (n : ℕ) :
    parkingClassFunction n = TauCeti.ClassFunction.ofFDRep (parkingFDRep ℂ n) :=
  (rfl)

end PermutationRepresentation

/-! ### Pollak circular-shift fixed-point enumeration -/

section FixedPoints

private def embedZMod {n : ℕ} (x : Fin n → Fin n) : Fin n → ZMod (n + 1) :=
  fun i ↦ ((x i).1 : ZMod (n + 1))

private theorem embedZMod_injective {n : ℕ} : Function.Injective (@embedZMod n) := by
  intro x y hxy; funext i
  have hi := congrArg ZMod.val (congrFun hxy i)
  rw [embedZMod, embedZMod, ZMod.val_natCast_of_lt (Nat.lt_succ_of_lt (x i).2),
    ZMod.val_natCast_of_lt (Nat.lt_succ_of_lt (y i).2)] at hi
  exact Fin.ext hi

private def IsGoodZMod {n : ℕ} (y : Fin n → ZMod (n + 1)) : Prop :=
  ∀ k : Fin n, k.1 + 1 ≤ (Finset.univ.filter fun i : Fin n ↦ (y i).val ≤ k.1).card

private theorem isGoodZMod_embedZMod {n : ℕ} (x : Fin n → Fin n) :
    IsGoodZMod (embedZMod x) ↔ IsParkingFunction x := by
  have hval : ∀ i : Fin n, (embedZMod x i).val = (x i).1 := fun i ↦
    ZMod.val_natCast_of_lt (Nat.lt_succ_of_lt (x i).2)
  simp only [IsGoodZMod, isParkingFunction_iff, hval, Fin.le_def]

private theorem exists_embedZMod_of_isGoodZMod {n : ℕ} {y : Fin n → ZMod (n + 1)}
    (hy : IsGoodZMod y) : ∃ x : Fin n → Fin n, IsParkingFunction x ∧ embedZMod x = y := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨Fin.elim0, isParkingFunction_iff.mpr fun j ↦ Fin.elim0 j,
      funext fun i ↦ Fin.elim0 i⟩
  · have hfull : (Finset.univ.filter fun i : Fin n ↦ (y i).val ≤ n - 1) = Finset.univ :=
      Finset.eq_univ_of_card _
        (le_antisymm (by simpa using Finset.card_filter_le (Finset.univ : Finset (Fin n)) _)
          (by simpa [Nat.sub_add_cancel hn] using hy ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩))
    have hlt : ∀ i : Fin n, (y i).val < n := fun i ↦ by
      have := (Finset.mem_filter.mp (hfull ▸ Finset.mem_univ i)).2; omega
    let x : Fin n → Fin n := fun i ↦ ⟨(y i).val, hlt i⟩
    have hembed : embedZMod x = y := funext fun i ↦ by simp [embedZMod, x]
    exact ⟨x, (isGoodZMod_embedZMod x).mp (hembed.symm ▸ hy), hembed⟩

private theorem shift_unique {n : ℕ} (y : Fin n → ZMod (n + 1)) {c₁ c₂ : ZMod (n + 1)}
    (h₁ : IsGoodZMod fun i ↦ y i + c₁) (h₂ : IsGoodZMod fun i ↦ y i + c₂) : c₁ = c₂ := by
  by_contra hne
  let z : Fin n → ZMod (n + 1) := fun i ↦ y i + c₁
  let e : ZMod (n + 1) := c₂ - c₁
  have he0 : e ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
  have hepos : 0 < e.val :=
    Nat.pos_of_ne_zero fun h ↦ he0 (by rw [← ZMod.natCast_zmod_val e, h]; simp)
  have helt : e.val < n + 1 := ZMod.val_lt e
  have hz2 : IsGoodZMod fun i ↦ z i + e := by convert h₂ using 1; funext i; simp [z, e]
  let d : ℕ := n + 1 - e.val
  let A := Finset.univ.filter fun i : Fin n ↦ (z i).val ≤ d - 1
  let B := Finset.univ.filter fun i : Fin n ↦ (z i + e).val ≤ e.val - 1
  have hA : d ≤ A.card := by
    simpa [A, show d - 1 + 1 = d by omega] using h₁ ⟨d - 1, by omega⟩
  have hB : e.val ≤ B.card := by
    simpa [B, Nat.sub_add_cancel hepos] using hz2 ⟨e.val - 1, by omega⟩
  have hdisj : Disjoint A B := Finset.disjoint_left.mpr fun i hiA hiB ↦ by
    have hzi := (Finset.mem_filter.mp hiA).2; have hzie := (Finset.mem_filter.mp hiB).2
    have hadd : (z i + e).val = (z i).val + e.val := by
      rw [ZMod.val_add, Nat.mod_eq_of_lt (by omega)]
    omega
  have hcard : d + e.val ≤ (A ∪ B).card := by
    rw [Finset.card_union_of_disjoint hdisj]; exact Nat.add_le_add hA hB
  have hle_n : (A ∪ B).card ≤ n := by simpa using Finset.card_le_univ (A ∪ B)
  omega

private theorem shift_exists {n : ℕ} (y : Fin n → ZMod (n + 1)) :
    ∃ c : ZMod (n + 1), IsGoodZMod fun i ↦ y i + c := by
  classical
  let cnt : ℕ → ℤ := fun r ↦
    ((Finset.univ.filter fun i : Fin n ↦ (y i).val = r % (n + 1)).card : ℤ) - 1
  let g : ℕ → ℤ := fun t ↦ ∑ r ∈ Finset.range t, cnt r
  have hdiff : ∀ a d : ℕ, d ≤ n + 1 → g (a + d) - g a =
      ((Finset.univ.filter fun i : Fin n ↦ (y i + -(a : ZMod (n + 1))).val < d).card : ℤ) -
        (d : ℤ) := fun a d hd ↦ by
    rw [(eq_sub_of_add_eq' (Finset.sum_range_add_sum_Ico cnt (Nat.le_add_right a d))).symm]
    simp only [cnt, Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Ico,
      Nat.add_sub_cancel_left, nsmul_eq_mul, mul_one]
    refine sub_left_inj.mpr ?_
    simp_rw [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    let s := (y i + -(a : ZMod (n + 1))).val
    have hs : s < n + 1 := ZMod.val_lt _
    have hiff : ∀ r ∈ Finset.Ico a (a + d), (y i).val = r % (n + 1) ↔ r = a + s := fun r hr ↦ by
      have har := Finset.mem_Ico.mp hr; constructor
      · intro hmod
        have hsub : y i + -(a : ZMod (n + 1)) = ((r - a : ℕ) : ZMod (n + 1)) := by
          rw [show y i = (r : ZMod (n + 1)) from by
            rw [← ZMod.natCast_zmod_val (y i), hmod, ZMod.natCast_mod], ← sub_eq_add_neg,
            Nat.cast_sub har.1]
        have hval : s = r - a := by dsimp only [s]; rw [hsub, ZMod.val_natCast_of_lt (by omega)]
        omega
      · rintro rfl; rw [← show ((a + s : ℕ) : ZMod (n + 1)) = y i by push_cast; simp [s],
          ZMod.val_natCast]
    have hsum : ∑ r ∈ Finset.Ico a (a + d),
          (if (y i).val = r % (n + 1) then (1 : ℤ) else 0) =
        ∑ r ∈ Finset.Ico a (a + d), (if r = a + s then (1 : ℤ) else 0) :=
      Finset.sum_congr rfl fun r hr ↦ by simp only [hiff r hr]
    rw [hsum, Finset.sum_ite_eq']; simp [Finset.mem_Ico]; rfl
  have hperiod : ∀ t : ℕ, g (t + (n + 1)) = g t - 1 := fun t ↦ by
    have hd := hdiff t (n + 1) le_rfl
    have huniv : (Finset.univ.filter fun i : Fin n ↦
        (y i + -(t : ZMod (n + 1))).val < n + 1) = Finset.univ := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact ZMod.val_lt _
    rw [huniv, Finset.card_univ, Fintype.card_fin] at hd; omega
  have hex : ∃ t, t < n + 1 ∧ ∀ u < n + 1, g t ≤ g u := by
    obtain ⟨t, ht, hmin⟩ := (Finset.range (n + 1)).exists_min_image g
      ⟨0, Finset.mem_range.mpr (Nat.succ_pos n)⟩
    exact ⟨t, Finset.mem_range.mp ht, fun u hu ↦ hmin u (Finset.mem_range.mpr hu)⟩
  let t₀ := Nat.find hex
  have ht₀ : t₀ < n + 1 ∧ ∀ u < n + 1, g t₀ ≤ g u := Nat.find_spec hex
  have ht₀_strict : ∀ u < t₀, g t₀ < g u := fun u hu ↦ by
    have hnot := Nat.find_min hex hu; push Not at hnot
    obtain ⟨v, hv, hlt⟩ := hnot (hu.trans ht₀.1); exact lt_of_le_of_lt (ht₀.2 v hv) hlt
  refine ⟨-(t₀ : ZMod (n + 1)), fun k ↦ ?_⟩
  have hge : 0 ≤ g (t₀ + (k.1 + 1)) - g t₀ := by
    rcases lt_or_ge (t₀ + (k.1 + 1)) (n + 1) with hlt | hge
    · have := ht₀.2 _ hlt; omega
    · have hrew : t₀ + (k.1 + 1) = (t₀ + (k.1 + 1) - (n + 1)) + (n + 1) := by omega
      have hper := hperiod (t₀ + (k.1 + 1) - (n + 1))
      have hstr := ht₀_strict (t₀ + (k.1 + 1) - (n + 1)) (by omega); rw [hrew, hper]; omega
  have hd := hdiff t₀ (k.1 + 1) (Nat.succ_le_of_lt (Nat.lt_succ_of_lt k.2))
  simp only [Nat.lt_succ_iff] at hd; rw [hd] at hge; dsimp only; omega

private theorem comp_perm_inv_eq_iff {α β : Type*} (σ : Equiv.Perm α) (y : α → β) :
    y ∘ ⇑σ⁻¹ = y ↔ ∀ a b : α, σ.SameCycle a b → y a = y b := by
  constructor
  · intro hy a b ⟨k, hk⟩
    have hstep : ∀ i : α, y (σ i) = y i := fun i ↦ by simpa using (congrFun hy (σ i)).symm
    have hinv : ∀ i : α, y (σ⁻¹ i) = y i := fun i ↦ congrFun hy i
    have hall : ∀ (k : ℤ) (c : α), y c = y ((σ ^ k) c) := fun k ↦ by
      induction k using Int.induction_on with
      | zero => intro c; simp
      | succ k ih => intro c; rw [zpow_add_one, Equiv.Perm.mul_apply, ← ih (σ c), hstep c]
      | pred k ih => intro c; rw [zpow_sub_one, Equiv.Perm.mul_apply, ← ih (σ⁻¹ c), hinv c]
    rw [← hk]; exact hall k a
  · intro h; funext i
    exact (h i (σ⁻¹ i)
      (Equiv.Perm.SameCycle.symm_apply_right (Equiv.Perm.SameCycle.refl σ i))).symm

private theorem card_orbit_quotient_eq_card_parts {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    let _ : Fintype (Quotient (Equiv.Perm.SameCycle.setoid σ)) := Fintype.ofFinite _
    Fintype.card (Quotient (Equiv.Perm.SameCycle.setoid σ)) = σ.partition.parts.card := by
  classical
  let _ : Fintype (Quotient (Equiv.Perm.SameCycle.setoid σ)) := Fintype.ofFinite _
  have h1 := Fintype.card_congr (Equiv.Perm.orbitQuotientEquivCycleFactorsSumFixedPoints σ)
  rw [Fintype.card_sum, Fintype.card_coe, Equiv.Perm.card_subtype_apply_eq] at h1
  change _ = Multiset.card σ.partition.parts
  rw [Equiv.Perm.card_parts_partition, Equiv.Perm.cycleType_def, Multiset.card_map,
    Finset.card_val]
  exact h1

/-- **Pollak fixed-point theorem**: the number of parking functions of length `n` fixed by
`σ : Equiv.Perm (Fin n)` is `(n + 1) ^ (ℓ(σ) - 1)`, where `ℓ(σ) = σ.partition.parts.card` is
the number of cycles (including fixed points) of `σ`. -/
public theorem card_filter_parkingFunctions_comp_eq (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    ((parkingFunctions n).filter fun x ↦ x ∘ ⇑σ⁻¹ = x).card =
      (n + 1) ^ (σ.partition.parts.card - 1) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have huniv : ((parkingFunctions 0).filter fun x ↦ x ∘ ⇑σ⁻¹ = x) = Finset.univ := by
      ext x; simp only [Finset.mem_filter, Finset.mem_univ, mem_parkingFunctions,
        isParkingFunction_iff, iff_true]
      exact ⟨fun j ↦ Fin.elim0 j, funext fun i ↦ Fin.elim0 i⟩
    rw [huniv, Finset.card_univ, show Fintype.card (Fin 0 → Fin 0) = 1 by simp]; simp
  · classical
    let F : {x : Fin n → Fin n // x ∈ parkingFunctions n ∧ x ∘ ⇑σ⁻¹ = x} × ZMod (n + 1) →
        {y : Fin n → ZMod (n + 1) // y ∘ ⇑σ⁻¹ = y} :=
      fun ⟨⟨x, hx⟩, c⟩ ↦ ⟨fun i ↦ embedZMod x i + c, funext fun i ↦ by
        have hxi := congrFun hx.2 i
        simp only [Function.comp_apply, embedZMod] at hxi ⊢; rw [hxi]⟩
    have hinj : Function.Injective F := by
      rintro ⟨⟨x₁, hx₁⟩, c₁⟩ ⟨⟨x₂, hx₂⟩, c₂⟩ heq
      have hfun : ∀ i, embedZMod x₁ i + c₁ = embedZMod x₂ i + c₂ :=
        congrFun (congrArg Subtype.val heq)
      have hshift₁ : IsGoodZMod fun i ↦ (embedZMod x₁ i + c₁) + (-c₁) := by
        convert (isGoodZMod_embedZMod x₁).mpr (mem_parkingFunctions.mp hx₁.1) using 1
        funext i; simp
      have hshift₂ : IsGoodZMod fun i ↦ (embedZMod x₁ i + c₁) + (-c₂) := by
        convert (isGoodZMod_embedZMod x₂).mpr (mem_parkingFunctions.mp hx₂.1) using 1
        funext i; rw [hfun i]; simp
      have hc : c₁ = c₂ := neg_injective (shift_unique _ hshift₁ hshift₂)
      subst hc; have hxx := embedZMod_injective (funext fun i ↦ add_right_cancel (hfun i))
      subst hxx; rfl
    have hsurj : Function.Surjective F := fun ⟨y, hy⟩ ↦ by
      obtain ⟨c, hc⟩ := shift_exists y
      obtain ⟨x, hxpf, hxe⟩ := exists_embedZMod_of_isGoodZMod hc
      have hxfix : x ∘ ⇑σ⁻¹ = x := embedZMod_injective (funext fun i ↦ by
        have h1 := congrFun hxe (σ⁻¹ i); have h2 := congrFun hxe i; have hyi := congrFun hy i
        simp only [Function.comp_apply] at hyi
        change embedZMod x (σ⁻¹ i) = embedZMod x i; rw [h1, h2, hyi])
      refine ⟨(⟨x, mem_parkingFunctions.mpr hxpf, hxfix⟩, -c), Subtype.ext (funext fun i ↦ ?_)⟩
      change embedZMod x i + -c = y i; rw [congrFun hxe i]; simp
    let _ : Fintype (Quotient (Equiv.Perm.SameCycle.setoid σ)) := Fintype.ofFinite _
    have hEquiv : {y : Fin n → ZMod (n + 1) // y ∘ ⇑σ⁻¹ = y} ≃
        (Quotient (Equiv.Perm.SameCycle.setoid σ) → ZMod (n + 1)) :=
      { toFun := fun ⟨y, hy⟩ ↦ Quotient.lift y ((comp_perm_inv_eq_iff σ y).mp hy)
        invFun := fun g ↦ ⟨fun i ↦ g (Quotient.mk _ i),
          (comp_perm_inv_eq_iff σ _).mpr fun _ _ hab ↦ congrArg g (Quotient.sound hab)⟩
        left_inv := fun ⟨_, _⟩ ↦ by ext i; rfl
        right_inv := fun g ↦ by funext q; induction q using Quotient.ind; rfl }
    have hcard := (Fintype.card_of_bijective ⟨hinj, hsurj⟩).trans (Fintype.card_congr hEquiv)
    rw [Fintype.card_prod, ZMod.card, Fintype.card_fun, ZMod.card,
      card_orbit_quotient_eq_card_parts] at hcard
    have hparts_pos : 1 ≤ σ.partition.parts.card := by
      by_contra hlt
      have h0 : σ.partition.parts.card = 0 := by omega
      have hsum := σ.partition.parts_sum
      rw [Multiset.card_eq_zero.mp h0, Multiset.sum_zero, Fintype.card_fin] at hsum; omega
    have hpow : (n + 1) ^ σ.partition.parts.card =
        (n + 1) ^ (σ.partition.parts.card - 1) * (n + 1) := by
      rw [← pow_succ, Nat.sub_add_cancel hparts_pos]
    have hsub : Fintype.card {x : Fin n → Fin n // x ∈ parkingFunctions n ∧ x ∘ ⇑σ⁻¹ = x} =
        ((parkingFunctions n).filter fun x ↦ x ∘ ⇑σ⁻¹ = x).card := by
      rw [Fintype.card_subtype]; congr 1; ext x; simp
    rw [hpow] at hcard; rw [← hsub]
    exact Nat.eq_of_mul_eq_mul_right (Nat.succ_pos n) hcard

/-- The character of `Combinatorics.parkingRep k n` counts fixed parking functions in `k`. -/
public theorem character_parkingRep (k : Type*) [Field k] (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    (parkingRep k n).character σ =
      (((parkingFunctions n).filter fun x ↦ x ∘ ⇑σ⁻¹ = x).card : k) := by
  classical
  let PF := {x : Fin n → Fin n // x ∈ parkingFunctions n}
  let b := Pi.basisFun k PF
  rw [Representation.character, LinearMap.trace_eq_matrix_trace k b, Matrix.trace]
  have hdiag : ∀ x : PF, (LinearMap.toMatrix b b (parkingRep k n σ)) x x =
      if x.1 ∘ ⇑σ⁻¹ = x.1 then (1 : k) else 0 := fun x ↦ by
    rw [LinearMap.toMatrix_apply, Pi.basisFun_repr, parkingRep_apply, Pi.basisFun_apply,
      Pi.single_apply]
    have hiff : (⟨x.1 ∘ ⇑σ, mem_parkingFunctions.mpr ((isParkingFunction_comp_equiv x.1 σ).mpr
        (mem_parkingFunctions.mp x.2))⟩ : PF) = x ↔ x.1 ∘ ⇑σ⁻¹ = x.1 := by
      rw [Subtype.ext_iff]
      exact ⟨fun h ↦ funext fun i ↦ by simpa using (congrFun h (σ⁻¹ i)).symm,
        fun h ↦ funext fun i ↦ by simpa using (congrFun h (σ i)).symm⟩
    split_ifs with h₁ h₂ h₂
    · rfl
    · exact absurd (hiff.mp h₁) h₂
    · exact absurd (hiff.mpr h₂) h₁
    · rfl
  simp_rw [Matrix.diag_apply, hdiag, Finset.sum_boole]; congr 1
  refine Finset.card_bij (fun x _ ↦ x.1)
    (fun x hx ↦ Finset.mem_filter.mpr ⟨x.2, (Finset.mem_filter.mp hx).2⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun y hy ↦ ⟨⟨y, (Finset.mem_filter.mp hy).1⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hy).2⟩, rfl⟩)

/-- Character formula for `Combinatorics.parkingFDRep` over any field `k`. -/
public theorem character_parkingFDRep (k : Type*) [Field k] (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    (parkingFDRep k n).character σ = (n + 1 : k) ^ (σ.partition.parts.card - 1) := by
  rw [FDRep.character, parkingFDRep_def, FDRep.of_ρ']
  change (parkingRep k n).character σ = _
  rw [character_parkingRep, card_filter_parkingFunctions_comp_eq]; push_cast; rfl

/-- Evaluation of `Combinatorics.parkingClassFunction` at a permutation `σ`:
`(parkingClassFunction n).1 σ = (n + 1 : ℂ) ^ (ℓ(σ) - 1)`. -/
@[simp, grind =]
public theorem parkingClassFunction_apply (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    (parkingClassFunction n).1 σ = (n + 1 : ℂ) ^ (σ.partition.parts.card - 1) := by
  rw [parkingClassFunction_def, TauCeti.ClassFunction.ofFDRep_apply]
  exact_mod_cast character_parkingFDRep ℂ n σ

/-- Dimension of the parking function representation `Combinatorics.parkingFDRep k n`:
`finrank_k (parkingFDRep k n) = (n + 1) ^ (n - 1)`. -/
public theorem finrank_parkingFDRep (k : Type*) [Field k] (n : ℕ) :
    Module.finrank k (parkingFDRep k n) = (n + 1) ^ (n - 1) := by
  change Module.finrank k ({x : Fin n → Fin n // x ∈ parkingFunctions n} → k) = _
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe, card_parkingFunctions]

end FixedPoints

/-! ### Frobenius characteristic `PF_n`, power-sum expansion, and Lagrange inversion -/

section FrobeniusCharacteristic

private theorem one_le_card_parts {n : ℕ} (hn : 1 ≤ n) (μ : n.Partition) :
    1 ≤ μ.parts.card := by
  by_contra hlt
  have h0 : μ.parts.card = 0 := by omega
  have hsum := μ.parts_sum; rw [Multiset.card_eq_zero.mp h0, Multiset.sum_zero] at hsum; omega

/-- The degree-`n` homogeneous parking Frobenius symmetric function
`PF_n := ∑_{μ ⊢ n} ((n + 1) ^ (ℓ(μ) - 1) / z_μ) • p_μ ∈ Λ_R^n`. -/
public noncomputable def parkingFrobeniusDeg (R : Type*) [CommRing R] [Algebra ℚ R] (n : ℕ) :
    TauCeti.stableSymmetricSubmodule R n :=
  ∑ μ : n.Partition,
    algebraMap ℚ R ((n + 1 : ℚ) ^ (μ.parts.card - 1) / (TauCeti.zPart μ : ℚ)) •
      TauCeti.stablePsumPartBases R μ

/-- Definitional unfolding of `Combinatorics.parkingFrobeniusDeg`. -/
public theorem parkingFrobeniusDeg_def (R : Type*) [CommRing R] [Algebra ℚ R] (n : ℕ) :
    parkingFrobeniusDeg R n =
      ∑ μ : n.Partition,
        algebraMap ℚ R ((n + 1 : ℚ) ^ (μ.parts.card - 1) / (TauCeti.zPart μ : ℚ)) •
          TauCeti.stablePsumPartBases R μ :=
  (rfl)

/-- The parking Frobenius symmetric function `PF_n ∈ Λ_R`, embedding
`Combinatorics.parkingFrobeniusDeg R n` in degree `n`. -/
public noncomputable def parkingFrobenius (R : Type*) [CommRing R] [Algebra ℚ R] (n : ℕ) :
    TauCeti.SymmetricFunction R :=
  DirectSum.of _ n (parkingFrobeniusDeg R n)

/-- Definitional unfolding of `Combinatorics.parkingFrobenius`. -/
public theorem parkingFrobenius_def (R : Type*) [CommRing R] [Algebra ℚ R] (n : ℕ) :
    parkingFrobenius R n = DirectSum.of _ n (parkingFrobeniusDeg R n) :=
  (rfl)

/-- In degree `0`, `Combinatorics.parkingFrobeniusDeg R 0` equals `1`. -/
@[simp, grind =]
public theorem parkingFrobeniusDeg_zero (R : Type*) [CommRing R] [Algebra ℚ R] :
    parkingFrobeniusDeg R 0 = TauCeti.stableSymmetricOne R := by
  rw [parkingFrobeniusDeg_def]
  let _ : Unique ((0 : ℕ).Partition) :=
    ⟨⟨Nat.Partition.indiscrete 0⟩, fun μ ↦ Subsingleton.elim μ _⟩
  rw [Fintype.sum_unique, show (default : (0 : ℕ).Partition) = Nat.Partition.indiscrete 0 from
    Subsingleton.elim _ _]
  have h0 : (Nat.Partition.indiscrete 0).parts = 0 := by simp
  have hz : TauCeti.zPart (Nat.Partition.indiscrete 0) = 1 := by rw [TauCeti.zPart_def, h0]; simp
  rw [h0, hz]; simp

/-- In degree `0`, `Combinatorics.parkingFrobenius R 0 = 1`. -/
@[simp, grind =]
public theorem parkingFrobenius_zero (R : Type*) [CommRing R] [Algebra ℚ R] :
    parkingFrobenius R 0 = 1 := by
  rw [parkingFrobenius_def, parkingFrobeniusDeg_zero,
    TauCeti.SymmetricFunction.of_stableSymmetricOne]

private theorem psumPart_congr_parts (X R : Type*) [Fintype X] [CommSemiring R] {m n : ℕ}
    {μ : m.Partition} {ν : n.Partition} (h : μ.parts = ν.parts) :
    MvPolynomial.psumPart X R μ = MvPolynomial.psumPart X R ν := by
  rw [MvPolynomial.psumPart, MvPolynomial.psumPart, h]

/-- **Stable Frobenius characteristic of the parking representation**:
`ch(parkingClassFunction n) = PF_n` in `SymmetricFunction ℂ`. -/
public theorem stableFrobeniusCharacteristic_parkingClassFunction (n : ℕ) :
    TauCeti.stableFrobeniusCharacteristic n (parkingClassFunction n) =
      parkingFrobenius ℂ n := by
  refine TauCeti.SymmetricFunction.ext_specialization fun d ↦ ?_
  rw [TauCeti.specialization_stableFrobeniusCharacteristic,
    TauCeti.frobeniusCharacteristicPoly_apply, parkingFrobenius_def,
    TauCeti.SymmetricFunction.specialization_of, parkingFrobeniusDeg_def, map_sum]
  push_cast
  let pmap : Equiv.Perm (Fin n) → n.Partition := fun π ↦
    ⟨π.partition.parts, π.partition.parts_pos, by simpa using π.partition.parts_sum⟩
  have hpart : ∀ π : Equiv.Perm (Fin n),
      (parkingClassFunction n).1 π • MvPolynomial.psumPart (Fin d) ℂ π.partition =
        (n + 1 : ℂ) ^ ((pmap π).parts.card - 1) • MvPolynomial.psumPart (Fin d) ℂ (pmap π) :=
    fun π ↦ by
      rw [parkingClassFunction_apply,
        psumPart_congr_parts (Fin d) ℂ (rfl : π.partition.parts = _)]
      rfl
  simp_rw [hpart]
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ)
    (t := (Finset.univ : Finset n.Partition)) (g := pmap) (fun _ _ ↦ Finset.mem_univ _),
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  have hfib : (∑ π ∈ Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦ pmap π = μ,
        (n + 1 : ℂ) ^ ((pmap π).parts.card - 1) • MvPolynomial.psumPart (Fin d) ℂ (pmap π)) =
      (Nat.card {π : Equiv.Perm (Fin n) // π.partition.parts = μ.parts} : ℂ) •
        ((n + 1 : ℂ) ^ (μ.parts.card - 1) • MvPolynomial.psumPart (Fin d) ℂ μ) := by
    rw [Finset.sum_congr rfl (fun π hπ ↦ by rw [(Finset.mem_filter.mp hπ).2]), Finset.sum_const,
      ← Nat.cast_smul_eq_nsmul ℂ, Nat.card_eq_fintype_card, Fintype.card_subtype]
    refine congrArg (· • ((n + 1 : ℂ) ^ (μ.parts.card - 1) • MvPolynomial.psumPart (Fin d) ℂ μ))
      (congrArg (Nat.cast (R := ℂ)) (congrArg Finset.card ?_))
    ext π; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h ↦ congrArg Nat.Partition.parts h, fun h ↦ Nat.Partition.ext h⟩
  rw [hfib, smul_smul, smul_smul, map_smul]; push_cast
  rw [TauCeti.coe_stableSymmetricProj_stablePsumPart_bases]
  refine congrArg (· • MvPolynomial.psumPart (Fin d) ℂ μ) ?_
  have hcs := congrArg (Nat.cast (R := ℂ)) (TauCeti.card_partition_parts_mul_zPart_fin n μ)
  push_cast at hcs
  have hnfac : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  have hzpos : (TauCeti.zPart μ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (TauCeti.zPart_pos μ).ne'
  rw [(eq_mul_inv_iff_mul_eq₀ hzpos).mpr hcs, inv_mul_cancel_left₀ hnfac]
  simp [div_eq_mul_inv, mul_comm]

/-- The Lagrange parameter of the complete homogeneous generating series `seriesH id` equals
`X * seriesNegE id` over any commutative ring `R`. -/
theorem lagrangeParam_seriesH_eq (R : Type*) [CommRing R] :
    PowerSeries.lagrangeParam
        (TauCeti.SymmetricFunction.seriesH (AlgHom.id R (TauCeti.SymmetricFunction R)))
        (PowerSeries.isUnit_iff_constantCoeff.mp
          (TauCeti.SymmetricFunction.isUnit_seriesH
            (AlgHom.id R (TauCeti.SymmetricFunction R)))) =
      PowerSeries.X *
        TauCeti.SymmetricFunction.seriesNegE (AlgHom.id R (TauCeti.SymmetricFunction R)) := by
  let idH := TauCeti.SymmetricFunction.seriesH (AlgHom.id R (TauCeti.SymmetricFunction R))
  let idNegE := TauCeti.SymmetricFunction.seriesNegE (AlgHom.id R (TauCeti.SymmetricFunction R))
  have hunit : IsUnit (PowerSeries.constantCoeff idH) :=
    PowerSeries.isUnit_iff_constantCoeff.mp (TauCeti.SymmetricFunction.isUnit_seriesH _)
  calc PowerSeries.lagrangeParam idH hunit
      = PowerSeries.lagrangeParam idH hunit * (idH * idNegE) := by
          rw [TauCeti.SymmetricFunction.seriesH_mul_seriesNegE, mul_one]
    _ = (PowerSeries.lagrangeParam idH hunit * idH) * idNegE := by rw [mul_assoc]
    _ = PowerSeries.X * idNegE := by rw [PowerSeries.lagrangeParam_mul_self]

private theorem seriesH_specNSmul {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (ρ : TauCeti.SymmetricFunction R →ₐ[R] A) (m : ℕ) :
    TauCeti.SymmetricFunction.seriesH (PaperLib.SymmetricFunction.specNSmul m ρ) =
      TauCeti.SymmetricFunction.seriesH ρ ^ m := by
  induction m with
  | zero =>
    ext n; rw [TauCeti.SymmetricFunction.coeff_seriesH, PaperLib.SymmetricFunction.specNSmul_zero,
      pow_zero, PowerSeries.coeff_one]
    rcases eq_or_ne n 0 with rfl | hn
    · simp only [TauCeti.stableHsymm_zero, TauCeti.SymmetricFunction.of_stableSymmetricOne,
        map_one, ↓reduceIte]
    · simp only [AlgHom.comp_apply, Bialgebra.counitAlgHom_apply,
        TauCeti.SymmetricFunction.counit_of_ne_zero R hn, map_zero, hn, ↓reduceIte]
  | succ m ih =>
    rw [PaperLib.SymmetricFunction.specNSmul_succ, PaperLib.SymmetricFunction.specUnion_def,
      TauCeti.SymmetricFunction.seriesH_plethysmAdd, ih, pow_succ]

private theorem of_stableHsymm_eq_sum_zPart_inv_smul_of_stablePsumPart (R : Type*) [CommRing R]
    [Algebra ℚ R] (n : ℕ) :
    (DirectSum.of _ n (TauCeti.stableHsymm R n) : TauCeti.SymmetricFunction R) =
      ∑ μ : n.Partition,
        algebraMap ℚ R (TauCeti.zPart μ : ℚ)⁻¹ •
          (DirectSum.of _ n (TauCeti.stablePsumPartBases R μ) : TauCeti.SymmetricFunction R) := by
  refine TauCeti.SymmetricFunction.ext_specialization fun d ↦ ?_
  rw [TauCeti.SymmetricFunction.specialization_of, TauCeti.coe_stableSymmetricProj_stableHsymm,
    map_sum]
  simp_rw [map_smul, TauCeti.SymmetricFunction.specialization_of,
    TauCeti.coe_stableSymmetricProj_stablePsumPart_bases]
  have hdc := TauCeti.sum_zPart_inv_smul_aeval_psumPart_mul_aeval_psumPart
    (σ := Fin d) (τ := Fin 1) (R := R) (S := MvPolynomial (Fin d) R)
    (MvPolynomial.X : Fin d → MvPolynomial (Fin d) R) (fun _ ↦ (1 : MvPolynomial (Fin d) R)) n
  have hp1 : ∀ μ : n.Partition, MvPolynomial.aeval (fun _ : Fin 1 ↦ (1 : MvPolynomial (Fin d) R))
      (MvPolynomial.psumPart (Fin 1) R μ) = 1 := fun μ ↦ by
    rw [MvPolynomial.psumPart, map_multiset_prod, Multiset.map_map]
    refine Multiset.prod_eq_one fun r hr ↦ ?_
    obtain ⟨k, _, rfl⟩ := Multiset.mem_map.mp hr
    rw [Function.comp_apply, MvPolynomial.psum, Fin.sum_univ_one, map_pow, MvPolynomial.aeval_X,
      one_pow]
  have hrhs : MvPolynomial.aeval (fun p : Fin d × Fin 1 ↦ (MvPolynomial.X p.1 :
        MvPolynomial (Fin d) R)) (MvPolynomial.hsymm (Fin d × Fin 1) R n) =
      MvPolynomial.hsymm (Fin d) R n := by
    let e : Fin d × Fin 1 ≃ Fin d := Equiv.prodUnique (Fin d) (Fin 1)
    rw [show (fun p : Fin d × Fin 1 ↦ (MvPolynomial.X p.1 : MvPolynomial (Fin d) R)) =
        MvPolynomial.X ∘ e from rfl, ← MvPolynomial.rename_eq_aeval, MvPolynomial.rename_hsymm]
  simp_rw [MvPolynomial.aeval_X_left_apply, hp1, mul_one] at hdc; rw [hdc, hrhs]

private theorem multiset_map_mul_prod {A : Type*} [CommRing A] (c : A) (t : Multiset A) :
    (t.map (c * ·)).prod = c ^ t.card * t.prod := by
  induction t using Multiset.induction_on with
  | empty => simp
  | @cons a t ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, ih, pow_succ']; ring

private theorem specNSmul_of_stablePsumPart {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (m : ℕ) (ρ : TauCeti.SymmetricFunction R →ₐ[R] A) {n : ℕ} (μ : n.Partition) :
    PaperLib.SymmetricFunction.specNSmul m ρ (DirectSum.of _ n (TauCeti.stablePsumPartBases R μ)) =
      (m : A) ^ μ.parts.card * ρ (DirectSum.of _ n (TauCeti.stablePsumPartBases R μ)) := by
  rw [TauCeti.SymmetricFunction.of_stablePsumPart_bases, map_multiset_prod, map_multiset_prod,
    Multiset.map_pmap, Multiset.map_pmap]
  have hmul :
      Multiset.pmap (fun k hk ↦ PaperLib.SymmetricFunction.specNSmul m ρ
        (DirectSum.of _ k (TauCeti.stablePsum R (Nat.pos_iff_ne_zero.mp hk)))) μ.parts
        (fun _ hk ↦ μ.parts_pos hk) =
      (Multiset.pmap (fun k hk ↦ ρ
        (DirectSum.of _ k (TauCeti.stablePsum R (Nat.pos_iff_ne_zero.mp hk)))) μ.parts
        (fun _ hk ↦ μ.parts_pos hk)).map ((m : A) * ·) := by
    rw [Multiset.map_pmap]; exact Multiset.pmap_congr μ.parts fun k _ hk _ ↦
      PaperLib.SymmetricFunction.specNSmul_of_stablePsum m ρ (Nat.pos_iff_ne_zero.mp hk)
  rw [hmul, multiset_map_mul_prod, Multiset.card_pmap]

/-- **Lagrange inversion formula for `PF_n`**: over any commutative `ℚ`-algebra `R`,
`PF_n = [t^{n+1}] lagrangeSeries (seriesH id)`. -/
theorem parkingFrobenius_eq_coeff_lagrangeSeries (R : Type*) [CommRing R] [Algebra ℚ R] (n : ℕ) :
    parkingFrobenius R n =
      PowerSeries.coeff (n + 1)
        (PowerSeries.lagrangeSeries
          (TauCeti.SymmetricFunction.seriesH (AlgHom.id R (TauCeti.SymmetricFunction R)))
          (PowerSeries.isUnit_iff_constantCoeff.mp
            (TauCeti.SymmetricFunction.isUnit_seriesH
              (AlgHom.id R (TauCeti.SymmetricFunction R))))) := by
  let idH := TauCeti.SymmetricFunction.seriesH (AlgHom.id R (TauCeti.SymmetricFunction R))
  have hunit : IsUnit (PowerSeries.constantCoeff idH) :=
    PowerSeries.isUnit_iff_constantCoeff.mp (TauCeti.SymmetricFunction.isUnit_seriesH _)
  have hlag := PowerSeries.nsmul_coeff_succ_lagrangeSeries idH hunit n
  have hcoeff : PowerSeries.coeff n (idH ^ (n + 1)) = ∑ μ : n.Partition,
      algebraMap ℚ R ((n + 1 : ℚ) ^ μ.parts.card / (TauCeti.zPart μ : ℚ)) •
        (DirectSum.of _ n (TauCeti.stablePsumPartBases R μ) : TauCeti.SymmetricFunction R) := by
    rw [← seriesH_specNSmul (AlgHom.id R (TauCeti.SymmetricFunction R)) (n + 1),
      TauCeti.SymmetricFunction.coeff_seriesH,
      of_stableHsymm_eq_sum_zPart_inv_smul_of_stablePsumPart, map_sum]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    rw [map_smul, specNSmul_of_stablePsumPart, AlgHom.id_apply, Nat.cast_add, Nat.cast_one,
      show (((n : TauCeti.SymmetricFunction R) + 1) ^ μ.parts.card) =
        algebraMap R (TauCeti.SymmetricFunction R)
          (algebraMap ℚ R ((n + 1 : ℚ) ^ μ.parts.card)) by simp,
      ← Algebra.smul_def, smul_smul, ← map_mul, div_eq_inv_mul, mul_comm]
  have hdiv : (algebraMap ℚ R (1 / (n + 1 : ℚ))) • ((n + 1) • PowerSeries.coeff (n + 1)
        (PowerSeries.lagrangeSeries idH hunit)) =
      PowerSeries.coeff (n + 1) (PowerSeries.lagrangeSeries idH hunit) := by
    rw [← Nat.cast_smul_eq_nsmul R (n + 1), smul_smul,
      show ((n + 1 : ℕ) : R) = algebraMap ℚ R (n + 1 : ℚ) by simp, ← map_mul,
      one_div_mul_cancel (by positivity), map_one, one_smul]
  rw [← hdiv, hlag, hcoeff, Finset.smul_sum, parkingFrobenius_def, parkingFrobeniusDeg_def,
    map_sum]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  rw [DirectSum.of_smul, smul_smul, ← map_mul]
  refine congrArg (· • (DirectSum.of _ n (TauCeti.stablePsumPartBases R μ) :
    TauCeti.SymmetricFunction R)) (congrArg (algebraMap ℚ R) ?_)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hμ : μ = Nat.Partition.indiscrete 0 := Subsingleton.elim μ _; subst hμ; simp
  · have hpow : (n + 1 : ℚ) ^ μ.parts.card =
        (n + 1 : ℚ) * (n + 1 : ℚ) ^ (μ.parts.card - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel (one_le_card_parts hn μ)]
    have hn0 : (n + 1 : ℚ) ≠ 0 := by positivity
    rw [hpow]; field_simp

/-- The shifted formal generating series of parking function Frobenius characteristics
`G(t) = ∑_{n ≥ 0} PF_n t^{n+1} ∈ Λ_R⟦t⟧`. -/
noncomputable def parkingFrobeniusSeries (R : Type*) [CommRing R] [Algebra ℚ R] :
    PowerSeries (TauCeti.SymmetricFunction R) :=
  PowerSeries.mk fun n ↦ if n = 0 then 0 else parkingFrobenius R (n - 1)

/-- Definitional unfolding of `Combinatorics.parkingFrobeniusSeries`. -/
theorem parkingFrobeniusSeries_def (R : Type*) [CommRing R] [Algebra ℚ R] :
    parkingFrobeniusSeries R =
      PowerSeries.mk fun n ↦ if n = 0 then 0 else parkingFrobenius R (n - 1) :=
  (rfl)

/-- Coefficient extraction for `Combinatorics.parkingFrobeniusSeries`. -/
@[simp, grind =]
theorem coeff_parkingFrobeniusSeries (R : Type*) [CommRing R] [Algebra ℚ R] (n : ℕ) :
    PowerSeries.coeff n (parkingFrobeniusSeries R) =
      if n = 0 then 0 else parkingFrobenius R (n - 1) := by
  rw [parkingFrobeniusSeries_def, PowerSeries.coeff_mk]

/-- The constant term of `Combinatorics.parkingFrobeniusSeries R` is `0`. -/
@[simp, grind =]
theorem constantCoeff_parkingFrobeniusSeries (R : Type*) [CommRing R] [Algebra ℚ R] :
    PowerSeries.constantCoeff (parkingFrobeniusSeries R) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_parkingFrobeniusSeries]; simp

/-- The `(n + 1)`-th coefficient of `Combinatorics.parkingFrobeniusSeries R` is `PF_n`. -/
theorem coeff_succ_parkingFrobeniusSeries (R : Type*) [CommRing R] [Algebra ℚ R] (n : ℕ) :
    PowerSeries.coeff (n + 1) (parkingFrobeniusSeries R) = parkingFrobenius R n := by
  simp

/-- **Generating series identity for parking functions**:
`∑_{n ≥ 0} PF_n t^{n+1} = lagrangeSeries (seriesH id)`. -/
theorem parkingFrobeniusSeries_eq_lagrangeSeries (R : Type*) [CommRing R] [Algebra ℚ R] :
    parkingFrobeniusSeries R =
      PowerSeries.lagrangeSeries
        (TauCeti.SymmetricFunction.seriesH (AlgHom.id R (TauCeti.SymmetricFunction R)))
        (PowerSeries.isUnit_iff_constantCoeff.mp
          (TauCeti.SymmetricFunction.isUnit_seriesH
            (AlgHom.id R (TauCeti.SymmetricFunction R)))) := by
  ext n; cases n with
  | zero => simp
  | succ n => rw [coeff_succ_parkingFrobeniusSeries, parkingFrobenius_eq_coeff_lagrangeSeries]

/-- **Functional equation** `X * H(G(X)) = G(X)` for `G = parkingFrobeniusSeries R`. -/
theorem X_mul_subst_parkingFrobeniusSeries (R : Type*) [CommRing R] [Algebra ℚ R] :
    PowerSeries.X *
        (TauCeti.SymmetricFunction.seriesH (AlgHom.id R (TauCeti.SymmetricFunction R))).subst
          (parkingFrobeniusSeries R) =
      parkingFrobeniusSeries R := by
  rw [parkingFrobeniusSeries_eq_lagrangeSeries]
  exact (PowerSeries.lagrangeSeries_eq_X_mul_subst _ _).symm

/-- **Compositional inverse identity** `(X * E(-X)) ∘ G = X` for
`G = parkingFrobeniusSeries R`. -/
theorem subst_parkingFrobeniusSeries_X_mul_seriesNegE (R : Type*) [CommRing R] [Algebra ℚ R] :
    (PowerSeries.X *
        TauCeti.SymmetricFunction.seriesNegE (AlgHom.id R (TauCeti.SymmetricFunction R))).subst
          (parkingFrobeniusSeries R) =
      PowerSeries.X := by
  rw [← lagrangeParam_seriesH_eq R, parkingFrobeniusSeries_eq_lagrangeSeries]
  exact PowerSeries.subst_lagrangeSeries_right _ _

/-- **Compositional inverse identity** `G ∘ (X * E(-X)) = X` for
`G = parkingFrobeniusSeries R`. -/
theorem parkingFrobeniusSeries_subst_X_mul_seriesNegE (R : Type*) [CommRing R] [Algebra ℚ R] :
    (parkingFrobeniusSeries R).subst
        (PowerSeries.X *
          TauCeti.SymmetricFunction.seriesNegE (AlgHom.id R (TauCeti.SymmetricFunction R))) =
      PowerSeries.X := by
  rw [← lagrangeParam_seriesH_eq R, parkingFrobeniusSeries_eq_lagrangeSeries]
  exact PowerSeries.subst_lagrangeSeries_left _ _

end FrobeniusCharacteristic

/-! ### Complete homogeneous basis expansion of `PF_n` -/

section HomogeneousExpansion

/-- Product of part-multiplicity factorials over `Finset.Icc 1 n` equals the product over
`μ.parts.toFinset` for any partition `μ : n.Partition`. -/
theorem prod_Icc_one_factorial_eq_prod_toFinset {n : ℕ} (μ : n.Partition) :
    ∏ i ∈ Finset.Icc 1 n, (μ.parts.count i).factorial =
      ∏ i ∈ μ.parts.toFinset, (μ.parts.count i).factorial := by
  have hsub : μ.parts.toFinset ⊆ Finset.Icc 1 n := fun i hi ↦
    Finset.mem_Icc.mpr ⟨μ.parts_pos (Multiset.mem_toFinset.mp hi),
      μ.parts_sum ▸ Multiset.le_sum_of_mem (Multiset.mem_toFinset.mp hi)⟩
  refine (Finset.prod_subset hsub fun i _ hi ↦ ?_).symm
  rw [Multiset.count_eq_zero_of_notMem (by simpa using hi), Nat.factorial_zero]

private theorem multiset_filter_pos_sum (m : Multiset ℕ) :
    (m.filter (0 < ·)).sum = m.sum := by
  conv_rhs => rw [← Multiset.filter_add_not (0 < ·) m]
  have h0 : (m.filter (fun k ↦ ¬ 0 < k)).sum = 0 :=
    Multiset.sum_eq_zero fun k hk ↦ by have := (Multiset.mem_filter.mp hk).2; omega
  rw [Multiset.sum_add, h0, add_zero]

private theorem prod_of_stableHsymm_filter_pos {R : Type*} [CommRing R] (m : Multiset ℕ) :
    (m.map fun k ↦ (DirectSum.of _ k (TauCeti.stableHsymm R k) :
        TauCeti.SymmetricFunction R)).prod =
      ((m.filter (0 < ·)).map fun k ↦ (DirectSum.of _ k (TauCeti.stableHsymm R k) :
        TauCeti.SymmetricFunction R)).prod := by
  conv_lhs => rw [← Multiset.filter_add_not (0 < ·) m]
  rw [Multiset.map_add, Multiset.prod_add]
  have h1 : ((m.filter fun k ↦ ¬ 0 < k).map fun k ↦
      (DirectSum.of _ k (TauCeti.stableHsymm R k) : TauCeti.SymmetricFunction R)).prod = 1 := by
    refine Multiset.prod_eq_one fun x hx ↦ ?_
    obtain ⟨k, hk, rfl⟩ := Multiset.mem_map.mp hx
    have hk0 : k = 0 := by have := (Multiset.mem_filter.mp hk).2; omega
    subst hk0; simp
  rw [h1, mul_one]

private def antidiagPosParts (n : ℕ) (l : Fin (n + 1) →₀ ℕ) : Multiset ℕ :=
  ((Finset.univ : Finset (Fin (n + 1))).val.map (fun i ↦ l i)).filter (0 < ·)

private noncomputable def partOfAntidiag {n : ℕ} (l : Fin (n + 1) →₀ ℕ)
    (hl : l ∈ Finset.finsuppAntidiag (Finset.univ : Finset (Fin (n + 1))) n) :
    n.Partition where
  parts := antidiagPosParts n l
  parts_pos {a} ha := (Multiset.mem_filter.mp ha).2
  parts_sum := by
    rw [antidiagPosParts, multiset_filter_pos_sum, Finset.sum_map_val]
    exact (Finset.mem_finsuppAntidiag.mp hl).1

private noncomputable def countOfPartition (n : ℕ) (μ : n.Partition) : Fin (n + 1) →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun k ↦
    if k.1 = 0 then n + 1 - μ.parts.card else μ.parts.count k.1

private theorem countOfPartition_apply (n : ℕ) (μ : n.Partition) (k : Fin (n + 1)) :
    countOfPartition n μ k = if k.1 = 0 then n + 1 - μ.parts.card else μ.parts.count k.1 :=
  rfl

private theorem image_succ_eq_Icc (n : ℕ) :
    (Finset.univ : Finset (Fin n)).image (fun k ↦ k.1 + 1) = Finset.Icc 1 n := by
  ext i; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_Icc]
  exact ⟨fun ⟨k, hk⟩ ↦ ⟨by omega, by have := k.2; omega⟩,
    fun ⟨h1, hn⟩ ↦ ⟨⟨i - 1, by omega⟩, by dsimp only; omega⟩⟩

private theorem degree_countOfPartition {n : ℕ} (μ : n.Partition) :
    (countOfPartition n μ).degree = n + 1 := by
  rw [Finsupp.degree_eq_sum, Fin.sum_univ_succ]
  simp only [countOfPartition_apply, Fin.val_zero, ↓reduceIte, Fin.val_succ, Nat.add_eq_zero_iff,
    one_ne_zero, and_false]
  rw [← Finset.sum_image (f := fun i ↦ μ.parts.count i) (g := fun k : Fin n ↦ k.1 + 1)
      (fun _ _ _ _ h ↦ Fin.ext (by dsimp only at h; omega)), image_succ_eq_Icc,
    Multiset.sum_count_eq_card fun a ha ↦ Finset.mem_Icc.mpr
      ⟨μ.parts_pos ha, μ.parts_sum ▸ Multiset.le_sum_of_mem ha⟩]
  have hle := μ.card_parts_le; omega

private theorem prod_countOfPartition_factorial {n : ℕ} (μ : n.Partition) :
    ((countOfPartition n μ).prod fun _ k ↦ k.factorial) =
      (n + 1 - μ.parts.card).factorial *
        ∏ i ∈ μ.parts.toFinset, (μ.parts.count i).factorial := by
  rw [Finsupp.prod_fintype _ _ (fun _ ↦ Nat.factorial_zero), Fin.prod_univ_succ]
  simp only [countOfPartition_apply, Fin.val_zero, ↓reduceIte, Fin.val_succ, Nat.add_eq_zero_iff,
    one_ne_zero, and_false]
  rw [← Finset.prod_image (f := fun i ↦ (μ.parts.count i).factorial)
      (g := fun k : Fin n ↦ k.1 + 1) (fun _ _ _ _ h ↦ Fin.ext (by dsimp only at h; omega)),
    image_succ_eq_Icc, prod_Icc_one_factorial_eq_prod_toFinset]

private noncomputable def antidiagFiberCard (n : ℕ) (μ : n.Partition) : ℕ :=
  ((Finset.finsuppAntidiag (Finset.univ : Finset (Fin (n + 1))) n).filter
    fun l ↦ antidiagPosParts n l = μ.parts).card

private theorem card_antidiag_fiber_eq {n : ℕ} (μ : n.Partition) :
    antidiagFiberCard n μ *
      ((n + 1 - μ.parts.card).factorial *
        ∏ i ∈ μ.parts.toFinset, (μ.parts.count i).factorial) = (n + 1).factorial := by
  classical
  have hocc := card_filter_occupationCount_eq (countOfPartition n μ) (degree_countOfPartition μ)
  rw [prod_countOfPartition_factorial] at hocc; rw [← hocc, antidiagFiberCard]; congr 1
  have hbound : ∀ {l : Fin (n + 1) →₀ ℕ},
      l ∈ Finset.finsuppAntidiag (Finset.univ : Finset (Fin (n + 1))) n →
      ∀ i, l i < n + 1 := fun hl i ↦ Nat.lt_succ_of_le
    ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans_eq
      (Finset.mem_finsuppAntidiag.mp hl).1)
  refine Finset.card_bij (fun l hl i ↦ ⟨l i, hbound (Finset.mem_filter.mp hl).1 i⟩)
    (fun l hl ↦ ?_) (fun _ _ _ _ h ↦ Finsupp.ext fun i ↦ congrArg Fin.val (congrFun h i))
    (fun x hx ↦ ?_)
  · obtain ⟨hmem, hfilt⟩ := Finset.mem_filter.mp hl
    let x : Fin (n + 1) → Fin (n + 1) := fun i ↦ ⟨l i, hbound hmem i⟩
    have hx_occ : ∀ k : Fin n, occupationCount x k.succ = countOfPartition n μ k.succ :=
      fun k ↦ by
      simp only [occupationCount_apply, countOfPartition_apply, Fin.val_succ,
        Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
      rw [← hfilt, antidiagPosParts, Multiset.count_filter, ite_eq_left (Nat.succ_pos k.1),
        Multiset.count_map, ← Finset.filter_val, Finset.card_val]
      congr 1; ext i; simp [x, Fin.ext_iff, eq_comm]
    rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
    ext k; refine Fin.cases ?_ (fun j ↦ hx_occ j) k
    have hsum1 := sum_occupationCount x; rw [Fin.sum_univ_succ] at hsum1
    have hsum2 := degree_countOfPartition μ
    rw [Finsupp.degree_eq_sum, Fin.sum_univ_succ] at hsum2
    have htail : ∑ j : Fin n, occupationCount x j.succ =
        ∑ j : Fin n, countOfPartition n μ j.succ := Finset.sum_congr rfl fun j _ ↦ hx_occ j
    dsimp only [x] at hsum1 htail; omega
  · have hx_occ := (Finset.mem_filter.mp hx).2
    let l : Fin (n + 1) →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i ↦ (x i).1
    have hfilt : antidiagPosParts n l = μ.parts := by
      ext a; by_cases ha0 : a = 0
      · subst ha0; rw [antidiagPosParts, Multiset.count_filter_of_neg (by omega),
          Multiset.count_eq_zero_of_notMem fun h ↦ absurd (μ.parts_pos h) (Nat.lt_irrefl 0)]
      · have hapos : 0 < a := Nat.pos_of_ne_zero ha0
        by_cases han : a < n + 1
        · have hk := congrArg (fun f : Fin (n + 1) →₀ ℕ ↦ f ⟨a, han⟩) hx_occ
          simp only [occupationCount_apply, countOfPartition_apply, ha0, ↓reduceIte] at hk
          rw [antidiagPosParts, Multiset.count_filter, ite_eq_left hapos, Multiset.count_map,
            ← Finset.filter_val, Finset.card_val, ← hk]
          congr 1; ext i; simp [l, Fin.ext_iff, eq_comm]
        · rw [antidiagPosParts, Multiset.count_eq_zero.mpr fun hm ↦ by
            obtain ⟨i, _, hi⟩ := Multiset.mem_map.mp (Multiset.mem_filter.mp hm).1
            have := (x i).2; change (x i).1 = a at hi; omega,
            Multiset.count_eq_zero.mpr fun hm ↦ by
            have := μ.parts_sum ▸ Multiset.le_sum_of_mem hm; omega]
    have hsum : l ∈ Finset.finsuppAntidiag (Finset.univ : Finset (Fin (n + 1))) n := by
      rw [Finset.mem_finsuppAntidiag]; refine ⟨?_, Finset.subset_univ _⟩
      have hms := multiset_filter_pos_sum (Finset.univ.val.map fun i ↦ l i)
      change (antidiagPosParts n l).sum = _ at hms
      rw [hfilt, μ.parts_sum, Finset.sum_map_val] at hms; exact hms.symm
    exact ⟨l, Finset.mem_filter.mpr ⟨hsum, hfilt⟩, funext fun i ↦ Fin.ext rfl⟩

/-- **Complete homogeneous basis expansion of `PF_n`**: for every `n ≥ 1` and commutative
`ℚ`-algebra `R`,
`PF_n = ∑_{μ ⊢ n} (n.descFactorial (ℓ(μ) - 1) / ∏_i m_i(μ)!) • h_μ`. -/
theorem parkingFrobenius_eq_sum_stableHsymmPart (R : Type*) [CommRing R] [Algebra ℚ R]
    {n : ℕ} (hn : 1 ≤ n) :
    parkingFrobenius R n =
      ∑ μ : n.Partition,
        algebraMap ℚ R
          ((n.descFactorial (μ.parts.card - 1) : ℚ) /
            (∏ i ∈ μ.parts.toFinset, (μ.parts.count i).factorial : ℚ)) •
          (DirectSum.of _ n (TauCeti.stableHsymmPart R μ) : TauCeti.SymmetricFunction R) := by
  classical
  let idH := TauCeti.SymmetricFunction.seriesH (AlgHom.id R (TauCeti.SymmetricFunction R))
  have hunit : IsUnit (PowerSeries.constantCoeff idH) :=
    PowerSeries.isUnit_iff_constantCoeff.mp (TauCeti.SymmetricFunction.isUnit_seriesH _)
  have hlag := PowerSeries.nsmul_coeff_succ_lagrangeSeries idH hunit n
  rw [← parkingFrobenius_eq_coeff_lagrangeSeries R n] at hlag
  have hprod : idH ^ (n + 1) = ∏ _ : Fin (n + 1), idH := by
    simp [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hcoeff : PowerSeries.coeff n (idH ^ (n + 1)) =
      ∑ μ : n.Partition, antidiagFiberCard n μ •
        (DirectSum.of _ n (TauCeti.stableHsymmPart R μ) : TauCeti.SymmetricFunction R) := by
    rw [hprod, PowerSeries.coeff_prod]
    let toPart : (Fin (n + 1) →₀ ℕ) → n.Partition := fun l ↦
      if hl : l ∈ Finset.finsuppAntidiag (Finset.univ : Finset (Fin (n + 1))) n then
        partOfAntidiag l hl
      else Nat.Partition.indiscrete n
    have hterm : ∀ l ∈ Finset.finsuppAntidiag (Finset.univ : Finset (Fin (n + 1))) n,
        (∏ i : Fin (n + 1), PowerSeries.coeff (l i) idH) =
          (DirectSum.of _ n (TauCeti.stableHsymmPart R (toPart l)) :
            TauCeti.SymmetricFunction R) := fun l hl ↦ by
      simp_rw [idH, TauCeti.SymmetricFunction.coeff_seriesH, AlgHom.id_apply]
      dsimp only [toPart]; rw [dite_eq_left hl, TauCeti.SymmetricFunction.of_stableHsymmPart]
      change _ = ((antidiagPosParts n l).map _).prod
      rw [antidiagPosParts, ← prod_of_stableHsymm_filter_pos, Multiset.map_map,
        Function.comp_def, Finset.prod_map_val]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_fiberwise_of_maps_to
      (s := Finset.finsuppAntidiag (Finset.univ : Finset (Fin (n + 1))) n)
      (t := (Finset.univ : Finset n.Partition)) (g := toPart)
      (f := fun l ↦ (DirectSum.of _ n (TauCeti.stableHsymmPart R (toPart l)) :
        TauCeti.SymmetricFunction R)) (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    rw [Finset.sum_congr rfl (fun l hl ↦ by rw [(Finset.mem_filter.mp hl).2]), Finset.sum_const,
      antidiagFiberCard]
    refine congrArg (· • (DirectSum.of _ n (TauCeti.stableHsymmPart R μ) :
      TauCeti.SymmetricFunction R)) (congrArg Finset.card ?_)
    ext l; simp only [Finset.mem_filter, toPart]
    exact ⟨fun ⟨hl, hp⟩ ↦ ⟨hl, by have := congrArg Nat.Partition.parts hp; rwa [dite_eq_left hl]
      at this⟩, fun ⟨hl, hp⟩ ↦ ⟨hl, by rw [dite_eq_left hl]; exact Nat.Partition.ext hp⟩⟩
  have hdiv : (algebraMap ℚ R (1 / (n + 1 : ℚ))) • ((n + 1) • parkingFrobenius R n) =
      parkingFrobenius R n := by
    rw [← Nat.cast_smul_eq_nsmul R (n + 1), smul_smul,
      show ((n + 1 : ℕ) : R) = algebraMap ℚ R (n + 1 : ℚ) by simp, ← map_mul,
      one_div_mul_cancel (by positivity), map_one, one_smul]
  rw [← hdiv, hlag.trans hcoeff, Finset.smul_sum]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  rw [← Nat.cast_smul_eq_nsmul R, smul_smul,
    show (antidiagFiberCard n μ : R) = algebraMap ℚ R (antidiagFiberCard n μ : ℚ) by simp,
    ← map_mul]
  refine congrArg (· • (DirectSum.of _ n (TauCeti.stableHsymmPart R μ) :
    TauCeti.SymmetricFunction R)) (congrArg (algebraMap ℚ R) ?_)
  have hfib := congrArg (Nat.cast (R := ℚ)) (card_antidiag_fiber_eq μ)
  push_cast at hfib
  have hparts_pos := one_le_card_parts hn μ; have hparts_le := μ.card_parts_le
  have hdesc := congrArg (Nat.cast (R := ℚ))
    (Nat.factorial_mul_descFactorial (n := n) (k := μ.parts.card - 1) (by omega))
  push_cast at hdesc
  have hfac_succ : ((n + 1).factorial : ℚ) = (n + 1 : ℚ) * (n.factorial : ℚ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have hsub : n + 1 - μ.parts.card = n - (μ.parts.card - 1) := by omega
  rw [hfac_succ, hsub, ← hdesc] at hfib
  rw [one_div_mul_eq_div, div_eq_div_iff (by positivity)
    (Finset.prod_ne_zero_iff.mpr fun _ _ ↦ by positivity)]
  apply mul_right_cancel₀ (by positivity : ((n - (μ.parts.card - 1)).factorial : ℚ) ≠ 0)
  calc (antidiagFiberCard n μ : ℚ) *
        (∏ i ∈ μ.parts.toFinset, ((μ.parts.count i).factorial : ℚ)) *
        ((n - (μ.parts.card - 1)).factorial : ℚ)
      = (antidiagFiberCard n μ : ℚ) * (((n - (μ.parts.card - 1)).factorial : ℚ) *
          ∏ i ∈ μ.parts.toFinset, ((μ.parts.count i).factorial : ℚ)) := by ring
    _ = (n + 1 : ℚ) * (((n - (μ.parts.card - 1)).factorial : ℚ) *
          (n.descFactorial (μ.parts.card - 1) : ℚ)) := hfib
    _ = _ := by ring

end HomogeneousExpansion

/-! ### Nontrivial small-degree witness checks -/

section Witnesses

/-- On `Fin 2`, `parkingClassFunction 2` evaluates to `3` on the identity and `1` on the
transposition `Equiv.swap 0 1`, while `finrank ℂ (parkingFDRep ℂ 2) = 3`. -/
theorem parkingClassFunction_witness_fin2 :
    (parkingClassFunction 2).1 1 = 3 ∧
      (parkingClassFunction 2).1 (Equiv.swap 0 1) = 1 ∧
      Module.finrank ℂ (parkingFDRep ℂ 2) = 3 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [parkingClassFunction_apply, Equiv.Perm.parts_partition_one]; norm_num
  · have hne : (0 : Fin 2) ≠ 1 := by decide
    rw [parkingClassFunction_apply, Equiv.Perm.parts_partition_swap hne]; norm_num
  · rw [finrank_parkingFDRep]; norm_num

end Witnesses

end Combinatorics
