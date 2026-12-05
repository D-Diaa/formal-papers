/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicTopology.HigherKTheoryChromatic.MilnorKTheory

import Mathlib.LinearAlgebra.TensorAlgebra.ToTensorPower
import Mathlib.RingTheory.DedekindDomain.Dvr
import Mathlib.RingTheory.LocalRing.ResidueField.Basic

/-!
# Graded DVR Tame Symbols, Specialization Maps, and Arbitrary-Degree Lifting

This module develops left and right unit-multiplication maps on Milnor $K$-theory, constructs the
graded Milnor--Bass--Tate tame residue homomorphism `dvrTame` and specialization homomorphism
`dvrSpec` for discrete valuation rings with functoriality under local homomorphisms, and establishes
the general-degree universal property `liftDegree` from multilinear Steinberg maps on
$K_n^{\mathrm{M}}(R)$ under standard Lean axioms.

## Main definitions

* `PaperLib.MilnorK.mulLeft`, `PaperLib.MilnorK.mulRight`: left and right unit-multiplication maps
  on $K_n^{\mathrm{M}}(R)$.
* `PaperLib.MilnorK.dvrTame`, `PaperLib.MilnorK.dvrSpec`: graded DVR tame residue and
  specialization homomorphisms.
* `PaperLib.MilnorK.multilinearMapOfAdd`, `PaperLib.MilnorK.liftDegree`: arbitrary-degree
  universal property from multilinear Steinberg maps.

## Main results

* `PaperLib.MilnorK.symbol_perm_exists_sign`, `PaperLib.MilnorK.hom_ext_symbol`: permutation
  skew-symmetry and symbol generation for $K_n^{\mathrm{M}}(R)$.
* `PaperLib.MilnorK.dvrTame_one_eq_tameHom`, `PaperLib.MilnorK.dvrTame_map_of_localHom`,
  `PaperLib.MilnorK.dvrSpec_map_units`: compatibility with degree-$1$ tame symbol, local
  functoriality, and specialization behavior.
* `PaperLib.MilnorK.liftDegree_symbol`: evaluation of `liftDegree` on Milnor symbols.

## References

* [J. Milnor, *Algebraic $K$-theory and quadratic forms*][milnor1970] (1970), Invent. Math. 9,
  318--344.
* [H. Bass and J. Tate, *The Milnor ring of a global field*][bass-tate1973] (1973), Lecture Notes
  in Math. 342, Springer, 349--446.
* [P. Gille and T. Szamuely, *Central Simple Algebras and Galois Cohomology*][gille-szamuely2017]
  (2017), 2nd ed., Cambridge Stud. Adv. Math. 165, Cambridge Univ. Press, Ch. 7.
-/

public section

open scoped DirectSum

namespace PaperLib.MilnorK

open _root_.MilnorKTheory

/-! ### Left and Right Unit Multiplication and Symbol Helpers -/

section SymbolHelpers

variable {R : Type*} [CommRing R]

/-- Left multiplication by $\{u\} \in K_1^{\mathrm{M}}(R)$ as an additive homomorphism
$K_n^{\mathrm{M}}(R) \to_+ K_{n+1}^{\mathrm{M}}(R)$. -/
noncomputable def mulLeft (n : ℕ) (u : Rˣ) : MilnorKGroup R n →+ MilnorKGroup R (n + 1) where
  toFun x := ⟨ofUnit u * x.1,
    Nat.add_comm 1 n ▸ SetLike.GradedMul.mul_mem (ofUnit_mem_homogeneous_one u) x.2⟩
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp [mul_add]

/-- Unfolding lemma for `PaperLib.MilnorK.mulLeft`. -/
theorem mulLeft_def (n : ℕ) (u : Rˣ) (x : MilnorKGroup R n) :
    mulLeft n u x = ⟨ofUnit u * x.1,
      Nat.add_comm 1 n ▸ SetLike.GradedMul.mul_mem (ofUnit_mem_homogeneous_one u) x.2⟩ := by
  rfl

/-- Coercion of `mulLeft n u x` to $K_*^{\mathrm{M}}(R)$. -/
@[simp, grind =] theorem coe_mulLeft (n : ℕ) (u : Rˣ) (x : MilnorKGroup R n) :
    (mulLeft n u x : MilnorKAlgebra R) = ofUnit u * x.1 := by rfl

/-- Left multiplication on a symbol prepends the unit via `Fin.cons`. -/
@[simp, grind =] theorem mulLeft_symbol {n : ℕ} (u : Rˣ) (v : Fin n → Rˣ) :
    mulLeft n u (symbol v) = symbol (Fin.cons u v) := by
  ext; rw [coe_mulLeft, coe_symbol_cons]

/-- Functoriality of `mulLeft` under ring homomorphisms. -/
theorem mulLeft_map {S : Type*} [CommRing S] (φ : R →+* S) (n : ℕ) (u : Rˣ)
    (x : MilnorKGroup R n) :
    MilnorKGroup.map (n + 1) φ (mulLeft n u x) =
      mulLeft n (Units.map (φ : R →* S) u) (MilnorKGroup.map n φ x) := by
  ext; simp

/-- Right multiplication by $\{u\} \in K_1^{\mathrm{M}}(R)$ as an additive homomorphism
$K_n^{\mathrm{M}}(R) \to_+ K_{n+1}^{\mathrm{M}}(R)$. -/
noncomputable def mulRight (n : ℕ) (u : Rˣ) : MilnorKGroup R n →+ MilnorKGroup R (n + 1) where
  toFun x := ⟨x.1 * ofUnit u, SetLike.GradedMul.mul_mem x.2 (ofUnit_mem_homogeneous_one u)⟩
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp [add_mul]

/-- Unfolding lemma for `PaperLib.MilnorK.mulRight`. -/
theorem mulRight_def (n : ℕ) (u : Rˣ) (x : MilnorKGroup R n) :
    mulRight n u x =
      ⟨x.1 * ofUnit u, SetLike.GradedMul.mul_mem x.2 (ofUnit_mem_homogeneous_one u)⟩ := by rfl

/-- Coercion of `mulRight n u x` to $K_*^{\mathrm{M}}(R)$. -/
@[simp, grind =] theorem coe_mulRight (n : ℕ) (u : Rˣ) (x : MilnorKGroup R n) :
    (mulRight n u x : MilnorKAlgebra R) = x.1 * ofUnit u := by rfl

/-- Coercion of `symbol (Fin.snoc u a)` to $K_*^{\mathrm{M}}(R)$. -/
theorem coe_symbol_snoc {n : ℕ} (u : Fin n → Rˣ) (a : Rˣ) :
    (symbol (Fin.snoc u a) : MilnorKAlgebra R) = (symbol u : MilnorKAlgebra R) * ofUnit a := by
  induction n with
  | zero =>
    rw [coe_symbol_zero, one_mul, coe_symbol, List.ofFn_succ, List.ofFn_zero, List.prod_cons,
      List.prod_nil, mul_one]
    congr 1
  | succ n ih =>
    have hcons : (Fin.snoc u a : Fin (n + 2) → Rˣ) =
        Fin.cons (u 0) (Fin.snoc (fun j : Fin n ↦ u j.succ) a) := by
      ext i
      refine Fin.cases ?_ ?_ i
      · simp [Fin.snoc]
      · intro j
        simp only [Fin.cons_succ, Fin.snoc, Fin.val_succ, Nat.succ_lt_succ_iff]
        split_ifs <;> rfl
    have hcons' : u = Fin.cons (u 0) (fun j : Fin n ↦ u j.succ) := by
      ext i; refine Fin.cases rfl (fun _ ↦ rfl) i
    rw [hcons, coe_symbol_cons, ih (fun j ↦ u j.succ), ← mul_assoc]
    conv_rhs => rw [hcons', coe_symbol_cons]

/-- Moving a unit from the last slot to the first slot of a symbol over a field multiplies by
$(-1)^n$. -/
theorem symbol_snoc_eq_zpow_smul_cons {F : Type*} [Field F] {n : ℕ}
    (u : Fin n → Fˣ) (a : Fˣ) :
    symbol (Fin.snoc u a) = (-1 : ℤ) ^ n • symbol (Fin.cons a u) := by
  ext
  rw [coe_symbol_snoc, SetLike.val_smul, coe_symbol_cons]
  simpa only [mul_one] using
    MilnorKAlgebra.mul_comm_of_homogeneous (symbol u).2 (ofUnit_mem_homogeneous_one a)

private theorem ofUnit_mul_comm_field {F : Type*} [Field F] (x y : Fˣ) :
    ofUnit y * ofUnit x = -(ofUnit x * ofUnit y) := by
  simpa [coe_symbol₂] using congrArg Subtype.val (symbol₂_symm y x)

private theorem listProd_perm_exists_sign {F : Type*} [Field F] {L₁ L₂ : List Fˣ}
    (h : L₁.Perm L₂) : ∃ s : ℤˣ, (L₁.map ofUnit).prod = (s : ℤ) • (L₂.map ofUnit).prod := by
  induction h with
  | nil => exact ⟨1, by simp⟩
  | cons x _ ih =>
    obtain ⟨s, hs⟩ := ih
    exact ⟨s, by simp only [List.map_cons, List.prod_cons, hs, mul_smul_comm]⟩
  | swap x y _ =>
    refine ⟨-1, ?_⟩
    simp only [List.map_cons, List.prod_cons, Units.val_neg, Units.val_one, neg_smul, one_smul]
    rw [← mul_assoc, ofUnit_mul_comm_field x y, neg_mul, mul_assoc]
  | trans _ _ ih₁ ih₂ =>
    obtain ⟨s₁, h₁⟩ := ih₁; obtain ⟨s₂, h₂⟩ := ih₂
    exact ⟨s₁ * s₂, by simp [h₁, h₂, mul_smul]⟩

/-- Permuting the slots of a symbol over a field changes it only by a sign
$s \in \mathbb{Z}^\times$. -/
theorem symbol_perm_exists_sign {F : Type*} [Field F] {n : ℕ} (σ : Equiv.Perm (Fin n))
    (u : Fin n → Fˣ) : ∃ s : ℤˣ, symbol (u ∘ σ) = (s : ℤ) • symbol u := by
  have hperm : ((List.finRange n).map (u ∘ σ)).Perm ((List.finRange n).map u) := by
    rw [← List.map_map]
    refine List.Perm.map u ?_
    exact (List.perm_ext_iff_of_nodup ((List.nodup_finRange n).map σ.injective)
      (List.nodup_finRange n)).mpr (fun i ↦ by
        simp only [List.mem_map, List.mem_finRange, true_and, iff_true]
        exact ⟨σ.symm i, by simp⟩)
  obtain ⟨s, hs⟩ := listProd_perm_exists_sign hperm
  refine ⟨s, ?_⟩
  ext
  simpa only [coe_symbol, List.ofFn_eq_map, List.map_map, Function.comp_def, SetLike.val_smul]
    using hs

/-- A symbol with $1$ in coordinate $i$ vanishes. -/
theorem symbol_update_one {n : ℕ} (u : Fin n → Rˣ) (i : Fin n) :
    symbol (Function.update u i 1) = 0 := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.cases ?_ ?_ i
    · ext; simp [ofUnit_one]
    · intro j
      have hupd : Function.update u j.succ 1 =
          Fin.cons (u 0) (Function.update (fun k ↦ u k.succ) j 1) := by
        ext k
        refine Fin.cases (by simp [Function.update, (Fin.succ_ne_zero j).symm])
          (fun _ ↦ by simp [Function.update]) k
      rw [hupd, ← mulLeft_symbol, ih _ j, map_zero]

/-- Multiplicativity of `symbol` in coordinate $i$. -/
theorem symbol_update_mul {n : ℕ} (u : Fin n → Rˣ) (i : Fin n) (a b : Rˣ) :
    symbol (Function.update u i (a * b)) =
      symbol (Function.update u i a) + symbol (Function.update u i b) := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.cases ?_ ?_ i
    · ext
      have h0 (c : Rˣ) : Function.update u 0 c = Fin.cons c (fun k : Fin n ↦ u k.succ) := by
        ext k; refine Fin.cases ?_ ?_ k <;> simp [Function.update]
      simp [h0, ofUnit_mul, add_mul]
    · intro j
      have hs (c : Rˣ) : Function.update u j.succ c =
          Fin.cons (u 0) (Function.update (fun k : Fin n ↦ u k.succ) j c) := by
        ext k
        refine Fin.cases (by simp [Function.update, (Fin.succ_ne_zero j).symm])
          (fun _ ↦ by simp [Function.update]) k
      simp only [hs, ← mulLeft_symbol, ih, map_add]

/-- Inversion law of `symbol` in coordinate $i$. -/
theorem symbol_update_inv {n : ℕ} (u : Fin n → Rˣ) (i : Fin n) (a : Rˣ) :
    symbol (Function.update u i a⁻¹) = -symbol (Function.update u i a) :=
  eq_neg_of_add_eq_zero_left <| by
    rw [← symbol_update_mul, inv_mul_cancel, symbol_update_one]

private theorem exists_closure_symbol_eq_mk :
    ∀ (n : ℕ) (y : TensorAlgebra ℤ (Additive Rˣ)), y ∈ tensorGrading R n →
      ∃ w ∈ AddSubgroup.closure (Set.range (symbol (R := R) (n := n))),
        (w : MilnorKAlgebra R) = Ideal.Quotient.mk (steinbergIdeal R) y
  | 0, y, hy => by
    change y ∈ LinearMap.range (TensorAlgebra.ι ℤ : Additive Rˣ →ₗ[ℤ] _) ^ 0 at hy
    rw [pow_zero, Submodule.mem_one] at hy
    obtain ⟨m, rfl⟩ := hy
    refine ⟨m • symbol Fin.elim0,
      AddSubgroup.zsmul_mem _ (AddSubgroup.subset_closure (Set.mem_range_self Fin.elim0)) m, ?_⟩
    rw [SetLike.val_smul, coe_symbol_zero, zsmul_one, ← MilnorKAlgebra.mk_eq_quotientMk,
      AlgHom.commutes]
    rfl
  | n + 1, y, hy => by
    change y ∈ LinearMap.range (TensorAlgebra.ι ℤ : Additive Rˣ →ₗ[ℤ] _) ^ (n + 1) at hy
    rw [pow_succ'] at hy
    refine Submodule.mul_induction_on hy ?_
      (fun _ _ ⟨wa, hwa, hea⟩ ⟨wb, hwb, heb⟩ ↦
        ⟨wa + wb, AddSubgroup.add_mem _ hwa hwb, by rw [Submodule.coe_add, hea, heb, map_add]⟩)
    rintro _ ⟨u, rfl⟩ z hz
    obtain ⟨w, hw, hweq⟩ := exists_closure_symbol_eq_mk n z hz
    have hmul_mem : mulLeft n (Additive.toMul u) w ∈
        AddSubgroup.closure (Set.range (symbol (R := R) (n := n + 1))) := by
      clear hweq
      induction hw using AddSubgroup.closure_induction with
      | mem _ hx =>
        obtain ⟨v, rfl⟩ := hx
        exact AddSubgroup.subset_closure ⟨Fin.cons (Additive.toMul u) v, by rw [mulLeft_symbol]⟩
      | zero => rw [map_zero]; exact AddSubgroup.zero_mem _
      | add _ _ _ _ ih₁ ih₂ => rw [map_add]; exact AddSubgroup.add_mem _ ih₁ ih₂
      | neg _ _ ih => rw [map_neg]; exact AddSubgroup.neg_mem _ ih
    exact ⟨mulLeft n (Additive.toMul u) w, hmul_mem, by
      rw [coe_mulLeft, hweq, ofUnit_def, ofMul_toMul, MilnorKAlgebra.mk_eq_quotientMk, ← map_mul]⟩

/-- Every $x \in K_n^{\mathrm{M}}(R)$ lies in the additive subgroup generated by symbols. -/
theorem span_symbol_eq_top (n : ℕ) :
    AddSubgroup.closure (Set.range (symbol (R := R) (n := n))) = ⊤ := by
  rw [eq_top_iff]; rintro x -
  obtain ⟨y, hy, hyx⟩ :=
    (TauCeti.GradedAlgebra.mem_quotientPiece_iff (tensorGrading R) (steinbergIdeal R)).mp x.2
  obtain ⟨w, hw, hweq⟩ := exists_closure_symbol_eq_mk n y hy
  rwa [← Subtype.ext (hweq.trans hyx)]

/-- Two additive homomorphisms out of $K_n^{\mathrm{M}}(R)$ agree iff they agree on every
symbol `symbol u`. -/
theorem hom_ext_symbol {B : Type*} [AddCommGroup B] {n : ℕ}
    {f g : MilnorKGroup R n →+ B} (h : ∀ u : Fin n → Rˣ, f (symbol u) = g (symbol u)) :
    f = g := by
  ext x
  have hmem : x ∈ AddSubgroup.closure (Set.range (symbol (R := R) (n := n))) := by
    rw [span_symbol_eq_top]; trivial
  induction hmem using AddSubgroup.closure_induction with
  | mem _ hy => obtain ⟨u, rfl⟩ := hy; exact h u
  | zero => rw [map_zero, map_zero]
  | add _ _ _ _ ihx ihy => rw [map_add, map_add, ihx, ihy]
  | neg _ _ ih => rw [map_neg, map_neg, ih]

end SymbolHelpers

/-! ### Milnor Extension Algebra and Graded DVR Tame Symbol -/

section DvrExt

private def negSignι (κ : Type*) [Field κ] : Additive κˣ →ₗ[ℤ] MilnorKAlgebra κ where
  toFun u := -ofUnit (Additive.toMul u)
  map_add' u v := by rw [toMul_add, ofUnit_mul, neg_add]
  map_smul' c u := by simp only [RingHom.id_apply, toMul_zsmul, ofUnit_zpow, zsmul_neg]

private theorem negSign_steinberg (κ : Type*) [Field κ] :
    ∀ x ∈ steinbergIdeal κ, TensorAlgebra.lift ℤ (negSignι κ) x = 0 := by
  intro x hx
  rw [steinbergIdeal_def, steinbergTwoSidedIdeal_def, TwoSidedIdeal.mem_asIdeal] at hx
  induction hx using TwoSidedIdeal.span_induction with
  | mem z hz =>
    obtain ⟨u, v, huv, rfl⟩ := (mem_steinbergRelators_iff κ).mp hz
    rw [map_mul, TensorAlgebra.lift_ι_apply, TensorAlgebra.lift_ι_apply]
    change (-ofUnit (Additive.toMul (Additive.ofMul u))) *
      (-ofUnit (Additive.toMul (Additive.ofMul v))) = 0
    rw [toMul_ofMul, toMul_ofMul, neg_mul_neg]; exact ofUnit_mul_ofUnit_eq_zero huv
  | zero => exact map_zero _
  | add _ _ _ _ ih₁ ih₂ => rw [map_add, ih₁, ih₂, add_zero]
  | neg _ _ ih => rw [map_neg, ih, neg_zero]
  | left_absorb _ _ _ ih => rw [map_mul, ih, mul_zero]
  | right_absorb _ _ _ ih => rw [map_mul, ih, zero_mul]

private def negSignAlgHom (κ : Type*) [Field κ] : MilnorKAlgebra κ →ₐ[ℤ] MilnorKAlgebra κ :=
  Ideal.Quotient.liftₐ (steinbergIdeal κ) (TensorAlgebra.lift ℤ (negSignι κ)) (negSign_steinberg κ)

@[simp] private theorem negSignAlgHom_ofUnit {κ : Type*} [Field κ] (u : κˣ) :
    negSignAlgHom κ (ofUnit u) = -ofUnit u := by
  rw [ofUnit_def, MilnorKAlgebra.mk_eq_quotientMk]
  have h := AlgHom.congr_fun
    (Ideal.Quotient.liftₐ_comp (steinbergIdeal κ) (TensorAlgebra.lift ℤ (negSignι κ))
      (negSign_steinberg κ))
    (TensorAlgebra.ι ℤ (Additive.ofMul u))
  rw [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk] at h
  change Ideal.Quotient.liftₐ (steinbergIdeal κ) (TensorAlgebra.lift ℤ (negSignι κ))
      (negSign_steinberg κ)
      (Ideal.Quotient.mk (steinbergIdeal κ) (TensorAlgebra.ι ℤ (Additive.ofMul u))) = _
  rw [h, TensorAlgebra.lift_ι_apply]
  simp [negSignι, ← MilnorKAlgebra.mk_eq_quotientMk, ← ofUnit_def]

private theorem two_zsmul_ofUnit_neg_one {κ : Type*} [CommRing κ] :
    (2 : ℤ) • ofUnit (-1 : κˣ) = 0 := by
  rw [← ofUnit_zpow, show (-1 : κˣ) ^ (2 : ℤ) = 1 from Units.ext (by norm_num), ofUnit_one]

private theorem negSignAlgHom_neg_one {κ : Type*} [Field κ] :
    negSignAlgHom κ (ofUnit (-1 : κˣ)) = ofUnit (-1 : κˣ) := by
  rw [negSignAlgHom_ofUnit, ← ofUnit_inv, show (-1 : κˣ)⁻¹ = -1 from Units.ext (by norm_num)]

private theorem negSignAlgHom_invol {κ : Type*} [Field κ] (x : MilnorKAlgebra κ) :
    negSignAlgHom κ (negSignAlgHom κ x) = x :=
  DFunLike.congr_fun (by ext u; simp :
    (negSignAlgHom κ).comp (negSignAlgHom κ) = AlgHom.id ℤ (MilnorKAlgebra κ)) x

private theorem negSignAlgHom_mem_homogeneous {κ : Type*} [Field κ] {n : ℕ}
    {x : MilnorKAlgebra κ} (hx : x ∈ MilnorKAlgebra.homogeneous κ n) :
    negSignAlgHom κ x = (-1 : ℤ) ^ n • x := by
  obtain ⟨y, hy, rfl⟩ :=
    (TauCeti.GradedAlgebra.mem_quotientPiece_iff (tensorGrading κ) (steinbergIdeal κ)).mp hx
  clear hx; rw [← MilnorKAlgebra.mk_eq_quotientMk]
  induction hy using Submodule.pow_induction_on_left' with
  | algebraMap r => rw [AlgHom.commutes, AlgHom.commutes, pow_zero, one_smul]
  | add _ _ _ _ _ ih₁ ih₂ => rw [map_add, map_add, smul_add, ih₁, ih₂]
  | mem_mul _ hm k a _ iha =>
    obtain ⟨u, rfl⟩ := hm
    have hu : MilnorKAlgebra.mk κ (TensorAlgebra.ι ℤ u) = ofUnit (Additive.toMul u) := by
      rw [ofUnit_def, ofMul_toMul]
    rw [map_mul, hu, map_mul, negSignAlgHom_ofUnit, iha, neg_mul, mul_smul_comm, ← neg_smul,
      ← neg_one_mul ((-1 : ℤ) ^ k), ← pow_succ']

private theorem mul_ofUnit_eq_ofUnit_mul_negSign {κ : Type*} [Field κ] (z : κˣ)
    (x : MilnorKAlgebra κ) : x * ofUnit z = ofUnit z * negSignAlgHom κ x := by
  obtain ⟨y, rfl⟩ := MilnorKAlgebra.mk_surjective κ x
  induction y using TensorAlgebra.induction with
  | algebraMap r => rw [AlgHom.commutes, AlgHom.commutes, Algebra.commutes]
  | ι u =>
    have hu : MilnorKAlgebra.mk κ (TensorAlgebra.ι ℤ u) = ofUnit (Additive.toMul u) := by
      rw [ofUnit_def, ofMul_toMul]
    rw [hu, negSignAlgHom_ofUnit, mul_neg]
    exact ofUnit_mul_comm_field z (Additive.toMul u)
  | add _ _ iha ihb => rw [map_add, add_mul, map_add, mul_add, iha, ihb]
  | mul _ _ iha ihb => rw [map_mul, map_mul, mul_assoc, ihb, ← mul_assoc, iha, mul_assoc]

private structure DvrExtAlgebra (κ : Type*) [Field κ] where
  val : MilnorKAlgebra κ × MilnorKAlgebra κ

namespace DvrExtAlgebra

variable {κ : Type*} [Field κ]

@[ext] private theorem ext {x y : DvrExtAlgebra κ} (h1 : x.val.1 = y.val.1)
    (h2 : x.val.2 = y.val.2) : x = y := by
  rcases x with ⟨⟨_, _⟩⟩; rcases y with ⟨⟨_, _⟩⟩; cases h1; cases h2; rfl

private instance : Ring (DvrExtAlgebra κ) where
  zero := ⟨0⟩
  add x y := ⟨x.val + y.val⟩
  neg x := ⟨-x.val⟩
  sub x y := ⟨x.val - y.val⟩
  nsmul n x := ⟨n • x.val⟩
  zsmul z x := ⟨z • x.val⟩
  one := ⟨(1, 0)⟩
  natCast n := ⟨((n : MilnorKAlgebra κ), 0)⟩
  intCast z := ⟨((z : MilnorKAlgebra κ), 0)⟩
  mul x y := ⟨(x.val.1 * y.val.1,
    x.val.2 * y.val.1 + negSignAlgHom κ x.val.1 * y.val.2 +
      x.val.2 * ofUnit (-1 : κˣ) * y.val.2)⟩
  add_assoc _ _ _ := ext (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add _ := ext (zero_add _) (zero_add _)
  add_zero _ := ext (add_zero _) (add_zero _)
  nsmul_zero _ := ext (zero_nsmul _) (zero_nsmul _)
  nsmul_succ _ _ := ext (succ_nsmul _ _) (succ_nsmul _ _)
  zsmul_zero' _ := ext (zero_zsmul _) (zero_zsmul _)
  zsmul_succ' n x := ext
    ((add_smul (n : ℤ) 1 x.val.1).trans (by rw [one_zsmul]; rfl))
    ((add_smul (n : ℤ) 1 x.val.2).trans (by rw [one_zsmul]; rfl))
  zsmul_neg' n x := ext
    (by change Int.negSucc n • x.val.1 = -(((n + 1 : ℕ) : ℤ) • x.val.1)
        rw [Int.negSucc_eq, show -(↑n + 1 : ℤ) = -((n + 1 : ℕ) : ℤ) by push_cast; ring,
          neg_zsmul])
    (by change Int.negSucc n • x.val.2 = -(((n + 1 : ℕ) : ℤ) • x.val.2)
        rw [Int.negSucc_eq, show -(↑n + 1 : ℤ) = -((n + 1 : ℕ) : ℤ) by push_cast; ring,
          neg_zsmul])
  neg_add_cancel _ := ext (neg_add_cancel _) (neg_add_cancel _)
  sub_eq_add_neg _ _ := ext (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)
  add_comm _ _ := ext (add_comm _ _) (add_comm _ _)
  mul_assoc a b c := by
    ext
    · exact mul_assoc _ _ _
    · change (a.val.2 * b.val.1 + negSignAlgHom κ a.val.1 * b.val.2 +
          a.val.2 * ofUnit (-1 : κˣ) * b.val.2) * c.val.1 +
        negSignAlgHom κ (a.val.1 * b.val.1) * c.val.2 +
        (a.val.2 * b.val.1 + negSignAlgHom κ a.val.1 * b.val.2 +
          a.val.2 * ofUnit (-1 : κˣ) * b.val.2) * ofUnit (-1 : κˣ) * c.val.2 =
        a.val.2 * (b.val.1 * c.val.1) +
        negSignAlgHom κ a.val.1 * (b.val.2 * c.val.1 + negSignAlgHom κ b.val.1 * c.val.2 +
          b.val.2 * ofUnit (-1 : κˣ) * c.val.2) +
        a.val.2 * ofUnit (-1 : κˣ) * (b.val.2 * c.val.1 + negSignAlgHom κ b.val.1 * c.val.2 +
          b.val.2 * ofUnit (-1 : κˣ) * c.val.2)
      simp only [add_mul, mul_add, map_mul, mul_assoc]
      rw [← mul_assoc b.val.1 (ofUnit (-1 : κˣ)) c.val.2,
        mul_ofUnit_eq_ofUnit_mul_negSign (-1 : κˣ) b.val.1]
      simp only [mul_assoc]
      abel
  one_mul x := ext (one_mul _) (by
    change 0 * x.val.1 + negSignAlgHom κ 1 * x.val.2 + 0 * ofUnit (-1 : κˣ) * x.val.2 = x.val.2
    simp)
  mul_one x := ext (mul_one _) (by
    change x.val.2 * 1 + negSignAlgHom κ x.val.1 * 0 + x.val.2 * ofUnit (-1 : κˣ) * 0 = x.val.2
    simp)
  left_distrib a b c := ext (mul_add _ _ _) (by
    change a.val.2 * (b.val.1 + c.val.1) + negSignAlgHom κ a.val.1 * (b.val.2 + c.val.2) +
        a.val.2 * ofUnit (-1 : κˣ) * (b.val.2 + c.val.2) =
      (a.val.2 * b.val.1 + negSignAlgHom κ a.val.1 * b.val.2 +
        a.val.2 * ofUnit (-1 : κˣ) * b.val.2) +
      (a.val.2 * c.val.1 + negSignAlgHom κ a.val.1 * c.val.2 +
        a.val.2 * ofUnit (-1 : κˣ) * c.val.2)
    simp [mul_add]; abel)
  right_distrib a b c := ext (add_mul _ _ _) (by
    change (a.val.2 + b.val.2) * c.val.1 + negSignAlgHom κ (a.val.1 + b.val.1) * c.val.2 +
        (a.val.2 + b.val.2) * ofUnit (-1 : κˣ) * c.val.2 =
      (a.val.2 * c.val.1 + negSignAlgHom κ a.val.1 * c.val.2 +
        a.val.2 * ofUnit (-1 : κˣ) * c.val.2) +
      (b.val.2 * c.val.1 + negSignAlgHom κ b.val.1 * c.val.2 +
        b.val.2 * ofUnit (-1 : κˣ) * c.val.2)
    simp [add_mul]; abel)
  zero_mul x := ext (zero_mul _) (by
    change 0 * x.val.1 + negSignAlgHom κ 0 * x.val.2 + 0 * ofUnit (-1 : κˣ) * x.val.2 = 0
    simp)
  mul_zero x := ext (mul_zero _) (by
    change x.val.2 * 0 + negSignAlgHom κ x.val.1 * 0 + x.val.2 * ofUnit (-1 : κˣ) * 0 = 0
    simp)
  natCast_zero := ext (Nat.cast_zero) rfl
  natCast_succ _ := ext (Nat.cast_succ _) (add_zero 0).symm
  intCast_ofNat _ := ext (Int.cast_natCast _) rfl
  intCast_negSucc _ := ext (Int.cast_negSucc _) neg_zero.symm

@[simp] private theorem fst_zero : (0 : DvrExtAlgebra κ).val.1 = 0 := rfl

@[simp] private theorem snd_zero : (0 : DvrExtAlgebra κ).val.2 = 0 := rfl

@[simp] private theorem fst_one : (1 : DvrExtAlgebra κ).val.1 = 1 := rfl

@[simp] private theorem snd_one : (1 : DvrExtAlgebra κ).val.2 = 0 := rfl

@[simp] private theorem fst_add (x y : DvrExtAlgebra κ) : (x + y).val.1 = x.val.1 + y.val.1 := rfl

@[simp] private theorem snd_add (x y : DvrExtAlgebra κ) : (x + y).val.2 = x.val.2 + y.val.2 := rfl

@[simp] private theorem fst_zsmul (z : ℤ) (x : DvrExtAlgebra κ) : (z • x).val.1 = z • x.val.1 := rfl

@[simp] private theorem snd_zsmul (z : ℤ) (x : DvrExtAlgebra κ) : (z • x).val.2 = z • x.val.2 := rfl

@[simp] private theorem fst_intCast (n : ℤ) : (n : DvrExtAlgebra κ).val.1 = n := rfl

@[simp] private theorem snd_intCast (n : ℤ) : (n : DvrExtAlgebra κ).val.2 = 0 := rfl

@[simp] private theorem fst_mul (x y : DvrExtAlgebra κ) : (x * y).val.1 = x.val.1 * y.val.1 := rfl

@[simp] private theorem snd_mul (x y : DvrExtAlgebra κ) :
    (x * y).val.2 = x.val.2 * y.val.1 + negSignAlgHom κ x.val.1 * y.val.2 +
      x.val.2 * ofUnit (-1 : κˣ) * y.val.2 := rfl

private theorem map_negSignAlgHom {κ' : Type*} [Field κ'] (ψ : κ →+* κ') (x : MilnorKAlgebra κ) :
    MilnorKAlgebra.map ψ (negSignAlgHom κ x) = negSignAlgHom κ' (MilnorKAlgebra.map ψ x) :=
  DFunLike.congr_fun (by ext u; simp :
    (MilnorKAlgebra.map ψ).comp (negSignAlgHom κ) =
      (negSignAlgHom κ').comp (MilnorKAlgebra.map ψ)) x

private def mapHom {κ' : Type*} [Field κ'] (ψ : κ →+* κ') (z : κ'ˣ) (e : ℤ) :
    DvrExtAlgebra κ →ₐ[ℤ] DvrExtAlgebra κ' where
  toFun p := ⟨(MilnorKAlgebra.map ψ p.val.1 + ofUnit z * MilnorKAlgebra.map ψ p.val.2,
    e • MilnorKAlgebra.map ψ p.val.2)⟩
  map_one' := by ext <;> simp
  map_mul' p q := by
    ext
    · dsimp
      set a₁ := MilnorKAlgebra.map ψ p.val.1; set b₁ := MilnorKAlgebra.map ψ p.val.2
      set a₂ := MilnorKAlgebra.map ψ q.val.1; set b₂ := MilnorKAlgebra.map ψ q.val.2
      have h1 : a₁ * (ofUnit z * b₂) = ofUnit z * (negSignAlgHom κ' a₁ * b₂) := by
        rw [← mul_assoc, mul_ofUnit_eq_ofUnit_mul_negSign, mul_assoc]
      have h2 : ofUnit z * b₁ * (ofUnit z * b₂) = ofUnit z * (b₁ * ofUnit (-1 : κ'ˣ) * b₂) := by
        have hzz : ofUnit z * ofUnit z = ofUnit z * ofUnit (-1 : κ'ˣ) := by
          simpa only [coe_symbol₂] using congrArg Subtype.val (symbol₂_self_eq_neg_one z)
        have hs : ofUnit z * (b₁ * ofUnit z) = ofUnit z * (b₁ * ofUnit (-1 : κ'ˣ)) := by
          rw [mul_ofUnit_eq_ofUnit_mul_negSign z b₁, ← mul_assoc, hzz, mul_assoc,
            ← mul_ofUnit_eq_ofUnit_mul_negSign (-1 : κ'ˣ) b₁]
        simpa only [mul_assoc] using congrArg (· * b₂) hs
      simp only [map_add, map_mul, add_mul, mul_add]
      rw [h1, h2, map_negSignAlgHom, show MilnorKAlgebra.map ψ (ofUnit (-1 : κˣ)) =
        ofUnit (-1 : κ'ˣ) from by simp]
      simp only [mul_assoc]; abel
    · dsimp
      set a₁ := MilnorKAlgebra.map ψ p.val.1; set b₁ := MilnorKAlgebra.map ψ p.val.2
      set a₂ := MilnorKAlgebra.map ψ q.val.1; set b₂ := MilnorKAlgebra.map ψ q.val.2
      have hcancel : e • (b₁ * (ofUnit z * b₂)) +
          e • (negSignAlgHom κ' (ofUnit z * b₁) * b₂) = 0 := by
        rw [map_mul, negSignAlgHom_ofUnit, neg_mul, ← mul_assoc,
          ← mul_ofUnit_eq_ofUnit_mul_negSign, neg_mul, ← smul_add, add_neg_cancel, smul_zero]
      have hsq : e • (e • (b₁ * ofUnit (-1 : κ'ˣ) * b₂)) =
          e • (b₁ * ofUnit (-1 : κ'ˣ) * b₂) := by
        obtain ⟨m, hm⟩ : Even (e * e - e) := by
          rcases Int.even_or_odd e with ⟨k, ht⟩ | ⟨k, ht⟩
          · exact ⟨2 * k * k - k, by rw [ht]; ring⟩
          · exact ⟨2 * k * k + k, by rw [ht]; ring⟩
        apply sub_eq_zero.mp
        have htwo : (2 : ℤ) • (b₁ * ofUnit (-1 : κ'ˣ) * b₂) =
            b₁ * ((2 : ℤ) • ofUnit (-1 : κ'ˣ)) * b₂ := by
          rw [← smul_mul_assoc, ← mul_smul_comm]
        rw [smul_smul, ← sub_smul, hm, ← two_mul, mul_comm 2 m, mul_smul, htwo,
          two_zsmul_ofUnit_neg_one, mul_zero, zero_mul, smul_zero]
      simp only [map_add, map_mul, add_mul, mul_add, smul_mul_assoc,
        mul_smul_comm, smul_add]
      rw [map_negSignAlgHom, show MilnorKAlgebra.map ψ (ofUnit (-1 : κˣ)) =
        ofUnit (-1 : κ'ˣ) from by simp, hsq]
      rw [show e • (b₁ * a₂) + e • (b₁ * (ofUnit z * b₂)) +
          (e • (negSignAlgHom κ' a₁ * b₂) +
            e • (negSignAlgHom κ' (ofUnit z) * negSignAlgHom κ' b₁ * b₂)) +
          e • (b₁ * ofUnit (-1 : κ'ˣ) * b₂) =
          e • (b₁ * a₂) + e • (negSignAlgHom κ' a₁ * b₂) + e • (b₁ * ofUnit (-1 : κ'ˣ) * b₂) +
          (e • (b₁ * (ofUnit z * b₂)) + e • (negSignAlgHom κ' (ofUnit z * b₁) * b₂)) by
        rw [map_mul]; abel, hcancel, add_zero]
  map_zero' := by ext <;> simp
  map_add' _ _ := by ext <;> simp [mul_add]; abel
  commutes' r := by ext <;> simp

end DvrExtAlgebra

section DvrTameDef

variable (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K]

private lemma dvrAddVal_mul_irred_inv_eq_zero {ϖ : R} (hϖ : Irreducible ϖ)
    (hπ : algebraMap R K ϖ ≠ 0) (a : Kˣ) :
    TauCeti.dvrAddVal R (a * Units.mk0 (algebraMap R K ϖ) hπ ^ (-TauCeti.dvrAddVal R a)) = 0 := by
  rw [TauCeti.dvrAddVal_mul, TauCeti.dvrAddVal_zpow, TauCeti.dvrAddVal_irreducible R hϖ hπ]; ring

private noncomputable def unitPart {ϖ : R} (hϖ : Irreducible ϖ) (hπ : algebraMap R K ϖ ≠ 0)
    (a : Kˣ) : Rˣ :=
  (TauCeti.existsUnique_units_map_eq_of_dvrAddVal_eq_zero R
    (dvrAddVal_mul_irred_inv_eq_zero R K hϖ hπ a)).choose

private theorem units_map_unitPart {ϖ : R} (hϖ : Irreducible ϖ) (hπ : algebraMap R K ϖ ≠ 0)
    (a : Kˣ) :
    Units.map (algebraMap R K : R →* K) (unitPart R K hϖ hπ a) =
      a * Units.mk0 (algebraMap R K ϖ) hπ ^ (-TauCeti.dvrAddVal R a) :=
  (TauCeti.existsUnique_units_map_eq_of_dvrAddVal_eq_zero R
    (dvrAddVal_mul_irred_inv_eq_zero R K hϖ hπ a)).choose_spec.1

private theorem unitPart_eq_of_eq {ϖ : R} (hϖ : Irreducible ϖ) (hπ : algebraMap R K ϖ ≠ 0)
    {a : Kˣ} {u : Rˣ} {k : ℤ}
    (ha : a = Units.map (algebraMap R K : R →* K) u * Units.mk0 (algebraMap R K ϖ) hπ ^ k) :
    unitPart R K hϖ hπ a = u := by
  have hk := TauCeti.dvrAddVal_eq_of_irreducible R hϖ hπ u k ha
  refine ((TauCeti.existsUnique_units_map_eq_of_dvrAddVal_eq_zero R
    (dvrAddVal_mul_irred_inv_eq_zero R K hϖ hπ a)).choose_spec.2 u ?_).symm
  rw [hk, ha, mul_assoc, ← zpow_add, add_neg_cancel, zpow_zero, mul_one]

private theorem unitPart_mul {ϖ : R} (hϖ : Irreducible ϖ) (hπ : algebraMap R K ϖ ≠ 0)
    (a b : Kˣ) : unitPart R K hϖ hπ (a * b) = unitPart R K hϖ hπ a * unitPart R K hϖ hπ b := by
  refine unitPart_eq_of_eq R K hϖ hπ (k := TauCeti.dvrAddVal R a + TauCeti.dvrAddVal R b) ?_
  have ha : a = Units.map (algebraMap R K : R →* K) (unitPart R K hϖ hπ a) *
      Units.mk0 (algebraMap R K ϖ) hπ ^ TauCeti.dvrAddVal R a := by
    rw [units_map_unitPart, mul_assoc, ← zpow_add, neg_add_cancel, zpow_zero, mul_one]
  have hb : b = Units.map (algebraMap R K : R →* K) (unitPart R K hϖ hπ b) *
      Units.mk0 (algebraMap R K ϖ) hπ ^ TauCeti.dvrAddVal R b := by
    rw [units_map_unitPart, mul_assoc, ← zpow_add, neg_add_cancel, zpow_zero, mul_one]
  rw [map_mul, zpow_add]; conv_lhs => rw [ha, hb]
  simp only [mul_assoc, mul_left_comm]

private noncomputable def dvrExtLift {ϖ : R} (hϖ : Irreducible ϖ) (hπ : algebraMap R K ϖ ≠ 0) :
    TensorAlgebra ℤ (Additive Kˣ) →ₐ[ℤ] DvrExtAlgebra (IsLocalRing.ResidueField R) :=
  let g : Additive Kˣ →+ DvrExtAlgebra (IsLocalRing.ResidueField R) :=
    { toFun := fun a ↦
        ⟨(ofUnit (Units.map (IsLocalRing.residue R : R →* IsLocalRing.ResidueField R)
            (unitPart R K hϖ hπ (Additive.toMul a))),
          TauCeti.dvrAddVal R (Additive.toMul a) •
            (1 : MilnorKAlgebra (IsLocalRing.ResidueField R)))⟩
      map_zero' := by
        have h1 : unitPart R K hϖ hπ 1 = 1 :=
          unitPart_eq_of_eq R K hϖ hπ (a := 1) (u := 1) (k := 0) (by simp)
        ext <;> simp [h1, ofUnit_one]
      map_add' := fun a b ↦ by
        ext <;> simp [toMul_add, unitPart_mul, TauCeti.dvrAddVal_mul, add_smul] }
  TensorAlgebra.lift ℤ g.toIntLinearMap

private theorem dvrExtLift_ι {ϖ : R} (hϖ : Irreducible ϖ) (hπ : algebraMap R K ϖ ≠ 0)
    (u : Kˣ) :
    dvrExtLift R K hϖ hπ (TensorAlgebra.ι ℤ (Additive.ofMul u)) =
      ⟨(ofUnit (Units.map (IsLocalRing.residue R : R →* IsLocalRing.ResidueField R)
          (unitPart R K hϖ hπ u)),
        TauCeti.dvrAddVal R u • (1 : MilnorKAlgebra (IsLocalRing.ResidueField R)))⟩ := by
  rw [dvrExtLift, TensorAlgebra.lift_ι_apply]; rfl

private theorem dvrExtLift_steinberg {ϖ : R} (hϖ : Irreducible ϖ) (hπ : algebraMap R K ϖ ≠ 0)
    (u v : Kˣ) (huv : (u : K) + (v : K) = 1) :
    dvrExtLift R K hϖ hπ (TensorAlgebra.ι ℤ (Additive.ofMul u)) *
      dvrExtLift R K hϖ hπ (TensorAlgebra.ι ℤ (Additive.ofMul v)) = 0 := by
  rw [dvrExtLift_ι, dvrExtLift_ι]
  set k := TauCeti.dvrAddVal R u; set w₁ := unitPart R K hϖ hπ u
  have hu_eq : u = Units.map (algebraMap R K : R →* K) w₁ *
      Units.mk0 (algebraMap R K ϖ) hπ ^ k := by
    rw [units_map_unitPart, mul_assoc, ← zpow_add, neg_add_cancel, zpow_zero, mul_one]
  have hresπ : IsLocalRing.residue R ϖ = 0 :=
    (IsLocalRing.residue_eq_zero_iff ϖ).mpr ((IsLocalRing.mem_maximalIdeal ϖ).mpr hϖ.not_isUnit)
  rcases lt_trichotomy k 0 with hk_neg | hk_zero | hk_pos
  · obtain ⟨m, hm⟩ : ∃ m : ℕ, k = -((m + 1 : ℕ) : ℤ) := ⟨(-k - 1).toNat, by omega⟩
    let r : R := -(w₁ : R) + ϖ ^ (m + 1)
    have hres_r : IsLocalRing.residue R r = -IsLocalRing.residue R (w₁ : R) := by
      simp [r, pow_succ, hresπ]
    have hne : IsLocalRing.residue R r ≠ 0 := by rw [hres_r, neg_ne_zero]; simp
    let w₂ : Rˣ := ((IsLocalRing.residue_ne_zero_iff_isUnit r).mp hne).unit
    have hv_eq : v = Units.map (algebraMap R K : R →* K) w₂ *
        Units.mk0 (algebraMap R K ϖ) hπ ^ k := by
      ext; rw [eq_sub_of_add_eq' huv, hu_eq, hm]
      simp only [Units.val_mul, Units.coe_map, MonoidHom.coe_ofClass, zpow_neg, zpow_natCast,
        Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val, Units.val_mk0, w₂, IsUnit.unit_spec,
        r, map_add, map_neg, map_pow]
      have hpow0 : algebraMap R K ϖ ^ (m + 1) ≠ 0 := pow_ne_zero _ hπ
      field_simp [hpow0]; ring
    set u₁ := Units.map (IsLocalRing.residue R : R →* IsLocalRing.ResidueField R) w₁
    have h_u₂ : ofUnit (Units.map (IsLocalRing.residue R : R →* IsLocalRing.ResidueField R)
        (unitPart R K hϖ hπ v)) = ofUnit u₁ + ofUnit (-1 : (IsLocalRing.ResidueField R)ˣ) := by
      rw [unitPart_eq_of_eq R K hϖ hπ hv_eq, show Units.map (IsLocalRing.residue R : R →* _) w₂ =
        (-1 : (IsLocalRing.ResidueField R)ˣ) * u₁ from Units.ext (by simpa [u₁, w₂] using hres_r),
        ofUnit_mul, add_comm]
    rw [TauCeti.dvrAddVal_eq_of_irreducible R hϖ hπ w₂ k hv_eq, h_u₂]
    obtain ⟨t, ht⟩ : Even (k + k * k) := by
      rcases Int.even_or_odd k with ⟨t, ht⟩ | ⟨t, ht⟩
      · exact ⟨t + 2 * t * t, by rw [ht]; ring⟩
      · exact ⟨2 * t * t + 3 * t + 1, by rw [ht]; ring⟩
    ext
    · simp only [DvrExtAlgebra.fst_mul, mul_add, DvrExtAlgebra.fst_zero]
      have hu1sq : ofUnit u₁ * ofUnit u₁ = ofUnit u₁ * ofUnit (-1 : _) := by
        simpa only [coe_symbol₂] using congrArg Subtype.val (symbol₂_self_eq_neg_one u₁)
      rw [hu1sq, ← two_nsmul, show (2 : ℕ) • (ofUnit u₁ * ofUnit (-1)) =
        ofUnit u₁ * ((2 : ℤ) • ofUnit (-1)) by rw [← mul_smul_comm]; norm_cast,
        two_zsmul_ofUnit_neg_one, mul_zero]
    · simp only [DvrExtAlgebra.snd_mul, negSignAlgHom_ofUnit, mul_add, smul_mul_assoc,
        mul_smul_comm, DvrExtAlgebra.snd_zero, one_mul, mul_one, smul_smul]
      rw [show k • ofUnit u₁ + k • ofUnit (-1 : (IsLocalRing.ResidueField R)ˣ) + k • -ofUnit u₁ +
        (k * k) • ofUnit (-1 : (IsLocalRing.ResidueField R)ˣ) =
        (k + k * k) • ofUnit (-1 : (IsLocalRing.ResidueField R)ˣ) by
          rw [smul_neg, add_smul]; abel,
        ht, ← two_mul, mul_comm 2 t, mul_smul, two_zsmul_ofUnit_neg_one, smul_zero]
  · have hu0 : u = Units.map (algebraMap R K : R →* K) w₁ := by simpa [hk_zero] using hu_eq
    let r : R := 1 - (w₁ : R)
    have hr0 : r ≠ 0 := fun hr0 ↦ v.ne_zero (by
      have h1 : (u : K) = 1 := by
        simpa [r, hu0] using (congrArg (algebraMap R K) (sub_eq_zero.mp hr0)).symm
      rw [eq_sub_of_add_eq' huv, h1, sub_self])
    obtain ⟨m, w₂, hrw⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hr0 hϖ
    have hv_eq : v = Units.map (algebraMap R K : R →* K) w₂ *
        Units.mk0 (algebraMap R K ϖ) hπ ^ (m : ℤ) := by
      ext; rw [eq_sub_of_add_eq' huv, hu0]
      simpa [r, map_mul, map_pow] using congrArg (algebraMap R K) hrw
    rw [unitPart_eq_of_eq R K hϖ hπ hv_eq, TauCeti.dvrAddVal_eq_of_irreducible R hϖ hπ w₂ m hv_eq,
      hk_zero, zero_smul]
    by_cases hm : m = 0
    · simp only [hm, Nat.cast_zero, zero_smul]
      ext
      · refine ofUnit_mul_ofUnit_eq_zero ?_
        have hres : (w₁ : R) + (w₂ : R) = 1 := by
          have : r = w₂ := by simpa [hm] using hrw
          simp [r] at this; linear_combination -this
        simpa using congrArg (IsLocalRing.residue R) hres
      · simp
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
      have hres_r : IsLocalRing.residue R r = 0 := by rw [hrw]; simp [pow_succ, hresπ]
      have hw₁_res : Units.map (IsLocalRing.residue R : R →* IsLocalRing.ResidueField R) w₁ = 1 :=
        Units.ext (sub_eq_zero.mp (by simpa [r] using hres_r)).symm
      rw [hw₁_res, ofUnit_one]; ext <;> simp
  · obtain ⟨m, hm⟩ : ∃ m : ℕ, k = ((m + 1 : ℕ) : ℤ) := ⟨(k - 1).toNat, by omega⟩
    let r : R := 1 - (w₁ : R) * ϖ ^ (m + 1)
    have hres_r : IsLocalRing.residue R r = 1 := by simp [r, pow_succ, hresπ]
    let w₂ : Rˣ := ((IsLocalRing.residue_ne_zero_iff_isUnit r).mp (hres_r ▸ one_ne_zero)).unit
    have hv_eq : v = Units.map (algebraMap R K : R →* K) w₂ *
        Units.mk0 (algebraMap R K ϖ) hπ ^ (0 : ℤ) := by
      ext; rw [eq_sub_of_add_eq' huv, hu_eq, hm]
      simp [w₂, r, map_sub, map_mul, map_pow]; norm_cast
    rw [unitPart_eq_of_eq R K hϖ hπ hv_eq, TauCeti.dvrAddVal_eq_of_irreducible R hϖ hπ w₂ 0 hv_eq,
      show Units.map (IsLocalRing.residue R : R →* IsLocalRing.ResidueField R) w₂ = 1 from
        Units.ext (by simpa [w₂] using hres_r), ofUnit_one, zero_smul]
    ext <;> simp

private noncomputable def dvrExtHom {ϖ : R} (hϖ : Irreducible ϖ) (hπ : algebraMap R K ϖ ≠ 0) :
    MilnorKAlgebra K →ₐ[ℤ] DvrExtAlgebra (IsLocalRing.ResidueField R) :=
  Ideal.Quotient.liftₐ (steinbergIdeal K) (dvrExtLift R K hϖ hπ) fun x hx ↦ by
    rw [steinbergIdeal_def, steinbergTwoSidedIdeal_def, TwoSidedIdeal.mem_asIdeal] at hx
    induction hx using TwoSidedIdeal.span_induction with
    | mem _ hz =>
      obtain ⟨u, v, huv, rfl⟩ := (mem_steinbergRelators_iff K).mp hz
      rw [map_mul]; exact dvrExtLift_steinberg R K hϖ hπ u v huv
    | zero => exact map_zero _
    | add _ _ _ _ ih₁ ih₂ => rw [map_add, ih₁, ih₂, add_zero]
    | neg _ _ ih => rw [map_neg, ih, neg_zero]
    | left_absorb _ _ _ ih => rw [map_mul, ih, mul_zero]
    | right_absorb _ _ _ ih => rw [map_mul, ih, zero_mul]

private theorem dvrExtHom_ofUnit {ϖ : R} (hϖ : Irreducible ϖ) (hπ : algebraMap R K ϖ ≠ 0)
    (u : Kˣ) :
    dvrExtHom R K hϖ hπ (ofUnit u) =
      ⟨(ofUnit (Units.map (IsLocalRing.residue R : R →* IsLocalRing.ResidueField R)
          (unitPart R K hϖ hπ u)),
        TauCeti.dvrAddVal R u • (1 : MilnorKAlgebra (IsLocalRing.ResidueField R)))⟩ := by
  rw [ofUnit_def, MilnorKAlgebra.mk_eq_quotientMk]
  exact dvrExtLift_ι R K hϖ hπ u

private theorem dvrExtHom_mem_homogeneous {ϖ : R} (hϖ : Irreducible ϖ) (hπ : algebraMap R K ϖ ≠ 0) :
    ∀ {m : ℕ} {x : MilnorKAlgebra K}, x ∈ MilnorKAlgebra.homogeneous K m →
      (dvrExtHom R K hϖ hπ x).val.1 ∈ MilnorKAlgebra.homogeneous (IsLocalRing.ResidueField R) m ∧
        (m = 0 → (dvrExtHom R K hϖ hπ x).val.2 = 0) ∧
        ∀ n : ℕ, m = n + 1 →
          (dvrExtHom R K hϖ hπ x).val.2 ∈ MilnorKAlgebra.homogeneous (IsLocalRing.ResidueField R) n
  | m, x, hx => by
    obtain ⟨y, hy, rfl⟩ :=
      (TauCeti.GradedAlgebra.mem_quotientPiece_iff (tensorGrading K) (steinbergIdeal K)).mp hx
    clear hx; rw [← MilnorKAlgebra.mk_eq_quotientMk]
    induction hy using Submodule.pow_induction_on_left' with
    | algebraMap r =>
      rw [AlgHom.commutes, AlgHom.commutes, eq_intCast]
      exact ⟨intCast_mem_homogeneous_zero _ r, fun _ ↦ rfl, fun _ h0 ↦ absurd h0 (by omega)⟩
    | add _ _ _ _ _ ih₁ ih₂ =>
      simp only [map_add, DvrExtAlgebra.fst_add, DvrExtAlgebra.snd_add]
      exact ⟨add_mem ih₁.1 ih₂.1, fun hk ↦ by rw [ih₁.2.1 hk, ih₂.2.1 hk, add_zero],
        fun n hn ↦ add_mem (ih₁.2.2 n hn) (ih₂.2.2 n hn)⟩
    | mem_mul _ hm k a _ iha =>
      obtain ⟨u, rfl⟩ := hm
      have hu : MilnorKAlgebra.mk K (TensorAlgebra.ι ℤ u) = ofUnit (Additive.toMul u) := by
        rw [ofUnit_def, ofMul_toMul]
      rw [map_mul, hu, map_mul, dvrExtHom_ofUnit]
      refine ⟨?_, fun h0 ↦ absurd h0 (by omega), fun n hn ↦ ?_⟩
      · rw [show k.succ = 1 + k from Nat.add_comm k 1]
        exact SetLike.GradedMul.mul_mem (ofUnit_mem_homogeneous_one _) iha.1
      · obtain rfl : n = k := by omega
        cases n with
        | zero =>
          simp only [DvrExtAlgebra.snd_mul, iha.2.1 rfl, mul_zero, add_zero, smul_one_mul]
          exact Submodule.smul_mem _ _ iha.1
        | succ j =>
          have ha2 := iha.2.2 j rfl
          simp only [DvrExtAlgebra.snd_mul, smul_one_mul]
          refine add_mem (add_mem (Submodule.smul_mem _ _ iha.1) ?_) ?_
          · have hneg : negSignAlgHom (IsLocalRing.ResidueField R)
                (ofUnit (Units.map (IsLocalRing.residue R : R →* IsLocalRing.ResidueField R)
                  (unitPart R K hϖ hπ (Additive.toMul u)))) ∈
                MilnorKAlgebra.homogeneous (IsLocalRing.ResidueField R) 1 := by
              rw [negSignAlgHom_mem_homogeneous (ofUnit_mem_homogeneous_one _)]
              exact Submodule.smul_mem _ _ (ofUnit_mem_homogeneous_one _)
            rw [show j + 1 = 1 + j from Nat.add_comm j 1]
            exact SetLike.GradedMul.mul_mem hneg ha2
          · rw [show j + 1 = 1 + j from Nat.add_comm j 1, smul_mul_assoc]
            exact Submodule.smul_mem _ _ <|
              SetLike.GradedMul.mul_mem (ofUnit_mem_homogeneous_one (-1 : _)) ha2

private theorem snd_dvrExtHom_indep {ϖ₁ ϖ₂ : R} (hϖ₁ : Irreducible ϖ₁)
    (hπ₁ : algebraMap R K ϖ₁ ≠ 0) (hϖ₂ : Irreducible ϖ₂) (hπ₂ : algebraMap R K ϖ₂ ≠ 0)
    (x : MilnorKAlgebra K) :
    (dvrExtHom R K hϖ₂ hπ₂ x).val.2 = (dvrExtHom R K hϖ₁ hπ₁ x).val.2 := by
  obtain ⟨u, hu⟩ := IsDiscreteValuationRing.associated_of_irreducible R hϖ₁ hϖ₂
  have heq : dvrExtHom R K hϖ₂ hπ₂ =
      (DvrExtAlgebra.mapHom (RingHom.id (IsLocalRing.ResidueField R))
        (Units.map (IsLocalRing.residue R : R →* _) u⁻¹) 1).comp (dvrExtHom R K hϖ₁ hπ₁) := by
    apply MilnorKAlgebra.algHom_ext; intro a
    have ha_eq : a = Units.map (algebraMap R K : R →* K) (unitPart R K hϖ₁ hπ₁ a *
          u ^ (-TauCeti.dvrAddVal R a)) *
        Units.mk0 (algebraMap R K ϖ₂) hπ₂ ^ TauCeti.dvrAddVal R a := by
      have hπ₂_eq : Units.mk0 (algebraMap R K ϖ₂) hπ₂ =
          Units.map (algebraMap R K : R →* K) u *
            Units.mk0 (algebraMap R K ϖ₁) hπ₁ := Units.ext <| by
        simpa [mul_comm] using congrArg (algebraMap R K) hu.symm
      rw [hπ₂_eq, mul_zpow, map_mul, map_zpow]
      calc
        a = Units.map (algebraMap R K : R →* K) (unitPart R K hϖ₁ hπ₁ a) *
              Units.mk0 (algebraMap R K ϖ₁) hπ₁ ^ TauCeti.dvrAddVal R a := by
          rw [units_map_unitPart, mul_assoc, ← zpow_add, neg_add_cancel, zpow_zero, mul_one]
        _ = (Units.map (algebraMap R K : R →* K) (unitPart R K hϖ₁ hπ₁ a) *
              Units.map (algebraMap R K : R →* K) u ^ (-TauCeti.dvrAddVal R a)) *
              (Units.map (algebraMap R K : R →* K) u ^ TauCeti.dvrAddVal R a *
                Units.mk0 (algebraMap R K ϖ₁) hπ₁ ^ TauCeti.dvrAddVal R a) := by
          rw [zpow_neg, mul_assoc, inv_mul_cancel_left]
    simp only [AlgHom.coe_comp, Function.comp_apply, dvrExtHom_ofUnit,
      unitPart_eq_of_eq R K hϖ₂ hπ₂ ha_eq]
    refine DvrExtAlgebra.ext ?_ ?_
    · dsimp only [DvrExtAlgebra.mapHom, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk,
        OneHom.coe_mk]
      have hinv : Units.map (IsLocalRing.residue R : R →* IsLocalRing.ResidueField R) u⁻¹ =
          (Units.map (IsLocalRing.residue R : R →* IsLocalRing.ResidueField R) u)⁻¹ :=
        map_inv _ u
      rw [MilnorKAlgebra.map_id, AlgHom.id_apply, AlgHom.id_apply,
        map_mul, map_zpow, ofUnit_mul, ofUnit_zpow, mul_smul_comm, mul_one,
        hinv, ofUnit_inv, smul_neg, ← neg_smul]
    · simp [DvrExtAlgebra.mapHom]
  simpa [DvrExtAlgebra.mapHom] using congrArg (fun φ : MilnorKAlgebra K →ₐ[ℤ] _ ↦ (φ x).val.2) heq

/-- **Graded DVR tame symbol** $\partial_R : K_{n+1}^{\mathrm{M}}(K) \to_+ K_n^{\mathrm{M}}(\kappa)$
for a discrete valuation ring $R$ with fraction field $K$ and residue field
$\kappa = R / \mathfrak{m}_R$, independent of the choice of uniformizer. -/
noncomputable def dvrTame (n : ℕ) :
    MilnorKGroup K (n + 1) →+ MilnorKGroup (IsLocalRing.ResidueField R) n where
  toFun x :=
    let ϖ := (IsDiscreteValuationRing.exists_irreducible R).choose
    have hϖ : Irreducible ϖ := (IsDiscreteValuationRing.exists_irreducible R).choose_spec
    have hπ : algebraMap R K ϖ ≠ 0 :=
      (map_ne_zero_iff (algebraMap R K) (IsFractionRing.injective R K)).mpr hϖ.ne_zero
    (-1 : ℤ) ^ n • ⟨(dvrExtHom R K hϖ hπ x.1).val.2,
      (dvrExtHom_mem_homogeneous R K hϖ hπ x.2).2.2 n rfl⟩
  map_zero' := by dsimp only; ext; simp
  map_add' _ _ := by dsimp only; ext; simp [smul_add]

private theorem coe_dvrTame_eq_of_irreducible {ϖ : R} (hϖ : Irreducible ϖ)
    (hπ : algebraMap R K ϖ ≠ 0) (n : ℕ) (x : MilnorKGroup K (n + 1)) :
    (dvrTame R K n x : MilnorKAlgebra (IsLocalRing.ResidueField R)) =
      (-1 : ℤ) ^ n • (dvrExtHom R K hϖ hπ x.1).val.2 := by
  change ((-1 : ℤ) ^ n • (dvrExtHom R K _ _ x.1).val.2) = _
  rw [snd_dvrExtHom_indep R K hϖ hπ _ _ x.1]

/-- **Graded DVR specialization homomorphism**
$s_\varpi : K_n^{\mathrm{M}}(K) \to_+ K_n^{\mathrm{M}}(\kappa)$ attached to a uniformizer
$\varpi \in R$, given by $s_\varpi(x) = \partial_R(x \cdot \{-\varpi\})$. -/
noncomputable def dvrSpec (ϖ : R) (hϖ : Irreducible ϖ) (n : ℕ) :
    MilnorKGroup K n →+ MilnorKGroup (IsLocalRing.ResidueField R) n :=
  (dvrTame R K n).comp (mulRight n (-Units.mk0 (algebraMap R K ϖ)
    ((map_ne_zero_iff (algebraMap R K) (IsFractionRing.injective R K)).mpr hϖ.ne_zero)))

/-- Unfolding lemma for `PaperLib.MilnorK.dvrSpec`. -/
theorem dvrSpec_def (ϖ : R) (hϖ : Irreducible ϖ) (n : ℕ) (x : MilnorKGroup K n) :
    dvrSpec R K ϖ hϖ n x = dvrTame R K n (mulRight n (-Units.mk0 (algebraMap R K ϖ)
      ((map_ne_zero_iff (algebraMap R K) (IsFractionRing.injective R K)).mpr hϖ.ne_zero)) x) := by
  rfl

variable {R K}

private theorem dvrExtHom_units_map {ϖ : R} (hϖ : Irreducible ϖ) (hπ : algebraMap R K ϖ ≠ 0)
    (u : Rˣ) :
    dvrExtHom R K hϖ hπ (ofUnit (Units.map (algebraMap R K : R →* K) u)) =
      ⟨(ofUnit (Units.map (IsLocalRing.residue R : R →* IsLocalRing.ResidueField R) u), 0)⟩ := by
  have h0 : Units.map (algebraMap R K : R →* K) u =
      Units.map (algebraMap R K : R →* K) u * Units.mk0 (algebraMap R K ϖ) hπ ^ (0 : ℤ) := by simp
  rw [dvrExtHom_ofUnit, unitPart_eq_of_eq R K hϖ hπ h0, TauCeti.dvrAddVal_units_map, zero_smul]

private theorem dvrExtHom_irreducible {ϖ : R} (hϖ : Irreducible ϖ) (hπ : algebraMap R K ϖ ≠ 0) :
    dvrExtHom R K hϖ hπ (ofUnit (Units.mk0 (algebraMap R K ϖ) hπ)) = ⟨(0, 1)⟩ := by
  have h1 : Units.mk0 (algebraMap R K ϖ) hπ =
      Units.map (algebraMap R K : R →* K) (1 : Rˣ) *
        Units.mk0 (algebraMap R K ϖ) hπ ^ (1 : ℤ) := by simp
  rw [dvrExtHom_ofUnit, unitPart_eq_of_eq R K hϖ hπ h1, map_one, ofUnit_one,
    TauCeti.dvrAddVal_irreducible R hϖ hπ, one_smul]

private theorem dvrExtHom_symbol_units {ϖ : R} (hϖ : Irreducible ϖ) (hπ : algebraMap R K ϖ ≠ 0) :
    ∀ {n : ℕ} (u : Fin n → Rˣ),
      dvrExtHom R K hϖ hπ (symbol fun i ↦ Units.map (algebraMap R K : R →* K) (u i)) =
        ⟨((symbol fun i ↦ Units.map (IsLocalRing.residue R : R →* IsLocalRing.ResidueField R)
          (u i) : MilnorKAlgebra (IsLocalRing.ResidueField R)), 0)⟩
  | 0, _ => by
    rw [coe_symbol_zero, map_one, coe_symbol_zero]
    rfl
  | n + 1, u => by
    have ih := dvrExtHom_symbol_units hϖ hπ (fun i : Fin n ↦ u i.succ)
    have hcons : (fun i : Fin (n + 1) ↦ Units.map (algebraMap R K : R →* K) (u i)) =
        Fin.cons (Units.map (algebraMap R K : R →* K) (u 0))
          (fun i : Fin n ↦ Units.map (algebraMap R K : R →* K) (u i.succ)) := by
      ext i; refine Fin.cases rfl (fun _ ↦ rfl) i
    have hcons' : (fun i : Fin (n + 1) ↦
          Units.map (IsLocalRing.residue R : R →* IsLocalRing.ResidueField R) (u i)) =
        Fin.cons (Units.map (IsLocalRing.residue R : R →* IsLocalRing.ResidueField R) (u 0))
          (fun i : Fin n ↦ Units.map (IsLocalRing.residue R : R →* _) (u i.succ)) := by
      ext i; refine Fin.cases rfl (fun _ ↦ rfl) i
    rw [hcons, coe_symbol_cons, map_mul, dvrExtHom_units_map, ih, hcons', coe_symbol_cons]
    ext <;> simp

private theorem coe_dvrSpec_eq_fst {ϖ : R} (hϖ : Irreducible ϖ) (hπ : algebraMap R K ϖ ≠ 0)
    (n : ℕ) (x : MilnorKGroup K n) :
    (dvrSpec R K ϖ hϖ n x : MilnorKAlgebra (IsLocalRing.ResidueField R)) =
      (dvrExtHom R K hϖ hπ x.1).val.1 := by
  rw [dvrSpec_def, coe_dvrTame_eq_of_irreducible R K hϖ hπ, coe_mulRight, map_mul]
  have hneg : -Units.mk0 (algebraMap R K ϖ) hπ =
      Units.map (algebraMap R K : R →* K) (-1 : Rˣ) * Units.mk0 (algebraMap R K ϖ) hπ :=
    Units.ext (by simp)
  have hpi : dvrExtHom R K hϖ hπ (ofUnit (-Units.mk0 (algebraMap R K ϖ) hπ)) =
      ⟨(ofUnit (-1 : (IsLocalRing.ResidueField R)ˣ), 1)⟩ := by
    rw [hneg, ofUnit_mul, map_add, dvrExtHom_units_map, dvrExtHom_irreducible]
    ext <;> simp
  rw [hpi, DvrExtAlgebra.snd_mul]
  obtain ⟨h1, _, _⟩ := dvrExtHom_mem_homogeneous R K hϖ hπ x.2
  have htwo : (dvrExtHom R K hϖ hπ x.1).val.2 * ofUnit (-1 : (IsLocalRing.ResidueField R)ˣ) +
      (dvrExtHom R K hϖ hπ x.1).val.2 * ofUnit (-1 : (IsLocalRing.ResidueField R)ˣ) = 0 := by
    rw [← two_nsmul, show (2 : ℕ) • ((dvrExtHom R K hϖ hπ x.1).val.2 *
      ofUnit (-1 : (IsLocalRing.ResidueField R)ˣ)) = (dvrExtHom R K hϖ hπ x.1).val.2 *
      ((2 : ℤ) • ofUnit (-1 : (IsLocalRing.ResidueField R)ˣ)) by rw [← mul_smul_comm]; norm_cast,
      two_zsmul_ofUnit_neg_one, mul_zero]
  rw [mul_one, mul_one, show (dvrExtHom R K hϖ hπ x.1).val.2 *
      ofUnit (-1 : (IsLocalRing.ResidueField R)ˣ) +
      negSignAlgHom (IsLocalRing.ResidueField R) (dvrExtHom R K hϖ hπ x.1).val.1 +
      (dvrExtHom R K hϖ hπ x.1).val.2 * ofUnit (-1 : (IsLocalRing.ResidueField R)ˣ) =
      negSignAlgHom (IsLocalRing.ResidueField R) (dvrExtHom R K hϖ hπ x.1).val.1 +
      ((dvrExtHom R K hϖ hπ x.1).val.2 * ofUnit (-1 : (IsLocalRing.ResidueField R)ˣ) +
        (dvrExtHom R K hϖ hπ x.1).val.2 * ofUnit (-1 : (IsLocalRing.ResidueField R)ˣ)) by abel,
    htwo, add_zero, negSignAlgHom_mem_homogeneous h1, smul_smul, ← mul_pow,
    show (-1 : ℤ) * -1 = 1 by norm_num, one_pow, one_smul]

/-- The graded tame symbol vanishes on symbols formed from units of $R$. -/
theorem dvrTame_map_units (n : ℕ) (x : MilnorKGroup R (n + 1)) :
    dvrTame R K n (MilnorKGroup.map (n + 1) (algebraMap R K) x) = 0 := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R
  have hπ : algebraMap R K ϖ ≠ 0 :=
    (map_ne_zero_iff (algebraMap R K) (IsFractionRing.injective R K)).mpr hϖ.ne_zero
  refine DFunLike.congr_fun (hom_ext_symbol
    (f := (dvrTame R K n).comp (MilnorKGroup.map (n + 1) (algebraMap R K)))
    (g := 0) fun u ↦ ?_) x
  ext
  simp only [AddMonoidHom.comp_apply, AddMonoidHom.zero_apply, ZeroMemClass.coe_zero,
    MilnorKGroup.map_symbol]
  rw [coe_dvrTame_eq_of_irreducible R K hϖ hπ, dvrExtHom_symbol_units hϖ hπ, smul_zero]

/-- Evaluation of `dvrTame` on $\{u_0, \dots, u_{n-1}, \varpi\}$ returns
$\{\bar{u}_0, \dots, \bar{u}_{n-1}\}$. -/
theorem dvrTame_symbolSnoc_units_irreducible {ϖ : R} (hϖ : Irreducible ϖ)
    (hπ : algebraMap R K ϖ ≠ 0) {n : ℕ} (u : Fin n → Rˣ) :
    dvrTame R K n (symbol (Fin.snoc (fun i ↦ Units.map (algebraMap R K : R →* K) (u i))
        (Units.mk0 (algebraMap R K ϖ) hπ))) =
      symbol (fun i ↦
        Units.map (IsLocalRing.residue R : R →* IsLocalRing.ResidueField R) (u i)) := by
  ext
  rw [coe_dvrTame_eq_of_irreducible R K hϖ hπ, coe_symbol_snoc,
    map_mul, dvrExtHom_symbol_units hϖ hπ, dvrExtHom_irreducible, DvrExtAlgebra.snd_mul]
  simp only [mul_zero, zero_mul, zero_add, add_zero, mul_one]
  rw [negSignAlgHom_mem_homogeneous (symbol _).2, smul_smul, ← mul_pow,
    show (-1 : ℤ) * -1 = 1 by norm_num, one_pow, one_smul]

/-- Evaluation of `dvrTame` on $\{\varpi, u_0, \dots, u_{n-1}\}$ returns
$(-1)^n \{\bar{u}_0, \dots, \bar{u}_{n-1}\}$. -/
theorem dvrTame_symbolCons_irreducible_units {ϖ : R} (hϖ : Irreducible ϖ)
    (hπ : algebraMap R K ϖ ≠ 0) {n : ℕ} (u : Fin n → Rˣ) :
    dvrTame R K n (symbol (Fin.cons (Units.mk0 (algebraMap R K ϖ) hπ)
        (fun i ↦ Units.map (algebraMap R K : R →* K) (u i)))) =
      (-1 : ℤ) ^ n • symbol (fun i ↦
        Units.map (IsLocalRing.residue R : R →* IsLocalRing.ResidueField R) (u i)) := by
  have h := congrArg (dvrTame R K n) (symbol_snoc_eq_zpow_smul_cons
    (fun i ↦ Units.map (algebraMap R K : R →* K) (u i)) (Units.mk0 (algebraMap R K ϖ) hπ))
  rw [dvrTame_symbolSnoc_units_irreducible hϖ hπ u, map_zsmul] at h
  simpa only [smul_smul, ← mul_pow, show (-1 : ℤ) * -1 = 1 by norm_num, one_pow, one_smul]
    using (congrArg (((-1 : ℤ) ^ n) • ·) h).symm

/-- Left multiplication by a unit of $R$ commutes with `dvrTame`. -/
theorem dvrTame_mulLeft_unit (n : ℕ) (u : Rˣ) (x : MilnorKGroup K (n + 1)) :
    dvrTame R K (n + 1) (mulLeft (n + 1) (Units.map (algebraMap R K : R →* K) u) x) =
      mulLeft n (Units.map (IsLocalRing.residue R : R →* IsLocalRing.ResidueField R) u)
        (dvrTame R K n x) := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R
  have hπ : algebraMap R K ϖ ≠ 0 :=
    (map_ne_zero_iff (algebraMap R K) (IsFractionRing.injective R K)).mpr hϖ.ne_zero
  ext
  rw [coe_dvrTame_eq_of_irreducible R K hϖ hπ, coe_mulLeft, coe_mulLeft, map_mul,
    dvrExtHom_units_map, DvrExtAlgebra.snd_mul]
  simp only [zero_mul, zero_add, add_zero, negSignAlgHom_ofUnit, neg_mul, smul_neg]
  rw [← neg_smul, pow_succ', neg_one_mul, neg_neg, ← mul_smul_comm,
    ← coe_dvrTame_eq_of_irreducible R K hϖ hπ]

/-- In degree $0$, `dvrTame` recovers `TauCeti.dvrAddVal`. -/
theorem dvrTame_zero_symbol₁ (a : Kˣ) :
    degreeZeroAddEquiv (IsLocalRing.ResidueField R) (dvrTame R K 0 (symbol₁ a)) =
      TauCeti.dvrAddVal R a := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R
  have hπ : algebraMap R K ϖ ≠ 0 :=
    (map_ne_zero_iff (algebraMap R K) (IsFractionRing.injective R K)).mpr hϖ.ne_zero
  rw [← (degreeZeroAddEquiv (IsLocalRing.ResidueField R)).apply_symm_apply (TauCeti.dvrAddVal R a)]
  congr 1; ext
  rw [coe_dvrTame_eq_of_irreducible R K hϖ hπ, pow_zero, one_smul, coe_symbol₁, dvrExtHom_ofUnit,
    degreeZeroAddEquiv_symm_apply_coe, zsmul_one]

/-- **Compatibility with degree-1 tame symbol**: at $n = 1$, `dvrTame` agrees with
`tameHom` via `degreeOneMulEquiv`. -/
theorem dvrTame_one_eq_tameHom (x : MilnorKGroup K 2) :
    degreeOneMulEquiv (IsLocalRing.ResidueField R) (tameHom R K (Multiplicative.ofAdd x)) =
      Multiplicative.ofAdd (dvrTame R K 1 x) := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R
  have hπ : algebraMap R K ϖ ≠ 0 :=
    (map_ne_zero_iff (algebraMap R K) (IsFractionRing.injective R K)).mpr hϖ.ne_zero
  let φ : MilnorKGroup K 2 →+ MilnorKGroup (IsLocalRing.ResidueField R) 1 :=
    AddMonoidHom.toMultiplicative.symm
      ((degreeOneMulEquiv (IsLocalRing.ResidueField R)).toMonoidHom.comp (tameHom R K))
  have hφ : φ = dvrTame R K 1 := hom_ext_symbol₂ fun a b ↦ by
    change Multiplicative.toAdd (degreeOneMulEquiv (IsLocalRing.ResidueField R)
      (tameHom R K (Multiplicative.ofAdd (symbol₂ a b)))) = dvrTame R K 1 (symbol₂ a b)
    set w₁ := unitPart R K hϖ hπ a; set k₁ := TauCeti.dvrAddVal R a
    set w₂ := unitPart R K hϖ hπ b; set k₂ := TauCeti.dvrAddVal R b
    have ha : a = Units.map (algebraMap R K : R →* K) w₁ *
        Units.mk0 (algebraMap R K ϖ) hπ ^ k₁ := by
      rw [units_map_unitPart, mul_assoc, ← zpow_add, neg_add_cancel, zpow_zero, mul_one]
    have hb : b = Units.map (algebraMap R K : R →* K) w₂ *
        Units.mk0 (algebraMap R K ϖ) hπ ^ k₂ := by
      rw [units_map_unitPart, mul_assoc, ← zpow_add, neg_add_cancel, zpow_zero, mul_one]
    rw [tameHom_ofAdd_symbol₂, TauCeti.tameSymbol_of_irreducible R K hϖ hπ ha hb]
    simp only [map_mul, map_zpow, degreeOneMulEquiv_apply, toAdd_mul, toAdd_zpow, toAdd_ofAdd]
    ext
    rw [coe_dvrTame_eq_of_irreducible R K hϖ hπ, coe_symbol₂, map_mul, dvrExtHom_ofUnit,
      dvrExtHom_ofUnit]
    simp only [Submodule.coe_add, SetLike.val_smul, coe_symbol₁,
      DvrExtAlgebra.snd_mul, pow_one, neg_one_zsmul, negSignAlgHom_ofUnit, smul_mul_assoc,
      mul_smul_comm, smul_smul, neg_add, mul_one, one_mul]
    have hneg_sq : -((k₂ * k₁) • ofUnit (-1 : (IsLocalRing.ResidueField R)ˣ)) =
        (k₁ * k₂) • ofUnit (-1 : (IsLocalRing.ResidueField R)ˣ) := by
      rw [mul_comm k₂ k₁, ← neg_smul, eq_comm, ← sub_eq_zero, ← sub_smul, sub_neg_eq_add,
        ← two_mul, mul_comm 2, mul_smul, two_zsmul_ofUnit_neg_one, smul_zero]
    rw [hneg_sq, smul_neg, neg_neg]
    simp only [neg_smul]
    abel
  exact Multiplicative.toAdd.injective (DFunLike.congr_fun hφ x)

/-- On $K_n^{\mathrm{M}}(R)$, `dvrSpec` agrees with `MilnorKGroup.map n (IsLocalRing.residue R)`. -/
theorem dvrSpec_map_units {ϖ : R} (hϖ : Irreducible ϖ) (n : ℕ) (x : MilnorKGroup R n) :
    dvrSpec R K ϖ hϖ n (MilnorKGroup.map n (algebraMap R K) x) =
      MilnorKGroup.map n (IsLocalRing.residue R) x := by
  have hπ : algebraMap R K ϖ ≠ 0 :=
    (map_ne_zero_iff (algebraMap R K) (IsFractionRing.injective R K)).mpr hϖ.ne_zero
  refine DFunLike.congr_fun (hom_ext_symbol
    (f := (dvrSpec R K ϖ hϖ n).comp (MilnorKGroup.map n (algebraMap R K)))
    (g := MilnorKGroup.map n (IsLocalRing.residue R)) fun u ↦ ?_) x
  ext
  simp only [AddMonoidHom.comp_apply, MilnorKGroup.map_symbol]
  rw [coe_dvrSpec_eq_fst hϖ hπ, dvrExtHom_symbol_units hϖ hπ]

/-- `dvrSpec` annihilates the chosen uniformizer $\varpi$. -/
theorem dvrSpec_irreducible {ϖ : R} (hϖ : Irreducible ϖ) (hπ : algebraMap R K ϖ ≠ 0) :
    dvrSpec R K ϖ hϖ 1 (symbol₁ (Units.mk0 (algebraMap R K ϖ) hπ)) = 0 := by
  ext; rw [coe_dvrSpec_eq_fst hϖ hπ, coe_symbol₁, dvrExtHom_irreducible]; rfl

/-- Functoriality of `dvrTame` under a local homomorphism of discrete valuation rings
$\psi : R \to R'$ extending to fraction fields $\psi_K : K \to K'$, scaling by the ramification
index $e = v_{R'}(\psi_K(\varpi))$. -/
theorem dvrTame_map_of_localHom {R' K' : Type*} [CommRing R'] [IsDomain R']
    [IsDiscreteValuationRing R'] [Field K'] [Algebra R' K'] [IsFractionRing R' K']
    (ψ : R →+* R') [IsLocalHom ψ] (ψK : K →+* K')
    (hcompat : ∀ r : R, ψK (algebraMap R K r) = algebraMap R' K' (ψ r))
    {ϖ : R} (hϖ : Irreducible ϖ) (hπ : algebraMap R K ϖ ≠ 0) (n : ℕ)
    (x : MilnorKGroup K (n + 1)) :
    dvrTame R' K' n (MilnorKGroup.map (n + 1) ψK x) =
      TauCeti.dvrAddVal R' (Units.mk0 (ψK (algebraMap R K ϖ))
          ((map_ne_zero_iff ψK ψK.injective).mpr hπ)) •
        MilnorKGroup.map n (IsLocalRing.ResidueField.map ψ) (dvrTame R K n x) := by
  obtain ⟨ϖ', hϖ'⟩ := IsDiscreteValuationRing.exists_irreducible R'
  have hπ' : algebraMap R' K' ϖ' ≠ 0 :=
    (map_ne_zero_iff (algebraMap R' K') (IsFractionRing.injective R' K')).mpr hϖ'.ne_zero
  set π' := Units.mk0 (ψK (algebraMap R K ϖ)) ((map_ne_zero_iff ψK ψK.injective).mpr hπ)
  set w' := unitPart R' K' hϖ' hπ' π'; set e := TauCeti.dvrAddVal R' π'
  have hπ_eq : π' = Units.map (algebraMap R' K' : R' →* K') w' *
      Units.mk0 (algebraMap R' K' ϖ') hπ' ^ e := by
    rw [units_map_unitPart, mul_assoc, ← zpow_add, neg_add_cancel, zpow_zero, mul_one]
  have heq : (dvrExtHom R' K' hϖ' hπ').comp (MilnorKAlgebra.map ψK) =
      (DvrExtAlgebra.mapHom (IsLocalRing.ResidueField.map ψ)
        (Units.map (IsLocalRing.residue R' : R' →* IsLocalRing.ResidueField R') w') e).comp
        (dvrExtHom R K hϖ hπ) := by
    apply MilnorKAlgebra.algHom_ext; intro a
    set u := unitPart R K hϖ hπ a; set k := TauCeti.dvrAddVal R a
    have ha_eq : Units.map (ψK : K →* K') a =
        Units.map (algebraMap R' K' : R' →* K') (Units.map (ψ : R →* R') u * w' ^ k) *
          Units.mk0 (algebraMap R' K' ϖ') hπ' ^ (e * k) := by
      have ha0 : a = Units.map (algebraMap R K : R →* K) u *
          Units.mk0 (algebraMap R K ϖ) hπ ^ k := by
        rw [units_map_unitPart, mul_assoc, ← zpow_add, neg_add_cancel, zpow_zero, mul_one]
      rw [ha0, map_mul, map_zpow, show Units.map (ψK : K →* K')
          (Units.map (algebraMap R K : R →* K) u) = Units.map (algebraMap R' K' : R' →* K')
          (Units.map (ψ : R →* R') u) from Units.ext (hcompat u),
        show Units.map (ψK : K →* K') (Units.mk0 (algebraMap R K ϖ) hπ) = π' from Units.ext rfl,
        hπ_eq, mul_zpow, map_mul, map_zpow, ← zpow_mul, mul_assoc]
    simp only [AlgHom.coe_comp, Function.comp_apply, MilnorKAlgebra.map_ofUnit, dvrExtHom_ofUnit,
      unitPart_eq_of_eq R' K' hϖ' hπ' ha_eq,
      TauCeti.dvrAddVal_eq_of_irreducible R' hϖ' hπ' _ _ ha_eq]
    refine DvrExtAlgebra.ext ?_ ?_
    · simp only [DvrExtAlgebra.mapHom, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk,
        OneHom.coe_mk, map_mul, map_zpow, ofUnit_mul, ofUnit_zpow, MilnorKAlgebra.map_ofUnit,
        map_zsmul, map_one, mul_smul_comm, mul_one]
      rw [show Units.map (IsLocalRing.ResidueField.map ψ :
            IsLocalRing.ResidueField R →* IsLocalRing.ResidueField R')
          (Units.map (IsLocalRing.residue R : R →* IsLocalRing.ResidueField R) u) =
          Units.map (IsLocalRing.residue R' : R' →* IsLocalRing.ResidueField R')
            (Units.map (ψ : R →* R') u) from
        Units.ext (IsLocalRing.ResidueField.map_residue ψ u)]
    · simp only [DvrExtAlgebra.mapHom, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk,
        OneHom.coe_mk, map_zsmul, map_one, smul_smul, mul_comm]
      rfl
  ext
  rw [coe_dvrTame_eq_of_irreducible R' K' hϖ' hπ', MilnorKGroup.coe_map, SetLike.val_smul,
    MilnorKGroup.coe_map, coe_dvrTame_eq_of_irreducible R K hϖ hπ, map_zsmul, smul_comm]
  have h2 := congrArg (fun φ : MilnorKAlgebra K →ₐ[ℤ] _ ↦ (φ x.1).val.2) heq
  simp only [AlgHom.coe_comp, Function.comp_apply, DvrExtAlgebra.mapHom, AlgHom.coe_mk,
    RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk] at h2
  rw [h2, smul_comm]

/-- Right multiplication by a unit of $R$ negates and commutes with `dvrTame`. -/
theorem dvrTame_mulRight_unit (n : ℕ) (u : Rˣ) (x : MilnorKGroup K (n + 1)) :
    dvrTame R K (n + 1) (mulRight (n + 1) (Units.map (algebraMap R K : R →* K) u) x) =
      -mulRight n (Units.map (IsLocalRing.residue R : R →* IsLocalRing.ResidueField R) u)
        (dvrTame R K n x) := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R
  have hπ : algebraMap R K ϖ ≠ 0 :=
    (map_ne_zero_iff (algebraMap R K) (IsFractionRing.injective R K)).mpr hϖ.ne_zero
  ext
  rw [Submodule.coe_neg, coe_dvrTame_eq_of_irreducible R K hϖ hπ, coe_mulRight, coe_mulRight,
    map_mul, dvrExtHom_units_map, DvrExtAlgebra.snd_mul, mul_zero, add_zero, mul_zero, add_zero]
  dsimp only
  rw [pow_succ', neg_one_mul, neg_smul, ← smul_mul_assoc,
    ← coe_dvrTame_eq_of_irreducible R K hϖ hπ]

/-- Right multiplication by a uniformizer $\varpi$ on elements of $K_n^{\mathrm{M}}(R)$ computes
reduction modulo $\mathfrak{m}_R$ under `dvrTame`. -/
theorem dvrTame_mulRight_irreducible {ϖ : R} (hϖ : Irreducible ϖ) (hπ : algebraMap R K ϖ ≠ 0)
    (n : ℕ) (y : MilnorKGroup R n) :
    dvrTame R K n (mulRight n (Units.mk0 (algebraMap R K ϖ) hπ)
        (MilnorKGroup.map n (algebraMap R K) y)) =
      MilnorKGroup.map n (IsLocalRing.residue R) y := by
  refine DFunLike.congr_fun (hom_ext_symbol
    (f := (dvrTame R K n).comp ((mulRight n (Units.mk0 (algebraMap R K ϖ) hπ)).comp
      (MilnorKGroup.map n (algebraMap R K))))
    (g := MilnorKGroup.map n (IsLocalRing.residue R)) fun u ↦ ?_) y
  simp only [AddMonoidHom.comp_apply, MilnorKGroup.map_symbol]
  ext
  rw [coe_dvrTame_eq_of_irreducible R K hϖ hπ, coe_mulRight, coe_symbol, map_mul]
  have hsub : symbol (Fin.snoc (fun i ↦ Units.map (algebraMap R K : R →* K) (u i))
      (Units.mk0 (algebraMap R K ϖ) hπ)) =
      mulRight n (Units.mk0 (algebraMap R K ϖ) hπ)
        (symbol fun i ↦ Units.map (algebraMap R K : R →* K) (u i)) := by
    ext; rw [coe_symbol_snoc, coe_mulRight]
  have heq := congrArg Subtype.val (dvrTame_symbolSnoc_units_irreducible hϖ hπ u)
  rw [hsub, coe_dvrTame_eq_of_irreducible R K hϖ hπ, coe_mulRight, map_mul] at heq
  simpa only [MilnorKGroup.coe_map, coe_symbol] using heq

/-- Left multiplication by a uniformizer $\varpi$ on elements of $K_n^{\mathrm{M}}(R)$ computes
$(-1)^n$ times reduction modulo $\mathfrak{m}_R$ under `dvrTame`. -/
theorem dvrTame_mulLeft_irreducible {ϖ : R} (hϖ : Irreducible ϖ) (hπ : algebraMap R K ϖ ≠ 0)
    (n : ℕ) (y : MilnorKGroup R n) :
    dvrTame R K n (mulLeft n (Units.mk0 (algebraMap R K ϖ) hπ)
        (MilnorKGroup.map n (algebraMap R K) y)) =
      (-1 : ℤ) ^ n • MilnorKGroup.map n (IsLocalRing.residue R) y := by
  refine DFunLike.congr_fun (hom_ext_symbol
    (f := (dvrTame R K n).comp ((mulLeft n (Units.mk0 (algebraMap R K ϖ) hπ)).comp
      (MilnorKGroup.map n (algebraMap R K))))
    (g := ((-1 : ℤ) ^ n • AddMonoidHom.id _).comp
      (MilnorKGroup.map n (IsLocalRing.residue R))) fun u ↦ ?_) y
  simp only [AddMonoidHom.comp_apply, MilnorKGroup.map_symbol, mulLeft_symbol,
    AddMonoidHom.smul_apply, AddMonoidHom.id_apply]
  exact dvrTame_symbolCons_irreducible_units hϖ hπ u

/-- Left multiplication by a unit of $R$ commutes with `dvrSpec`. -/
theorem dvrSpec_mulLeft_unit {ϖ : R} (hϖ : Irreducible ϖ) (n : ℕ) (u : Rˣ)
    (x : MilnorKGroup K n) :
    dvrSpec R K ϖ hϖ (n + 1) (mulLeft n (Units.map (algebraMap R K : R →* K) u) x) =
      mulLeft n (Units.map (IsLocalRing.residue R : R →* IsLocalRing.ResidueField R) u)
        (dvrSpec R K ϖ hϖ n x) := by
  have hπ : algebraMap R K ϖ ≠ 0 :=
    (map_ne_zero_iff (algebraMap R K) (IsFractionRing.injective R K)).mpr hϖ.ne_zero
  ext
  rw [coe_dvrSpec_eq_fst hϖ hπ, coe_mulLeft, coe_mulLeft, map_mul, dvrExtHom_units_map,
    DvrExtAlgebra.fst_mul, coe_dvrSpec_eq_fst hϖ hπ]

/-- Degree-$1$ evaluation of `dvrTame` on $\{a, b\} \in K_2^{\mathrm{M}}(K)$ recovers
$\{ \mathrm{tameSymbol}\; a\; b \}$. -/
theorem dvrTame_one_symbol₂ (a b : Kˣ) :
    dvrTame R K 1 (symbol₂ a b) = symbol₁ (TauCeti.tameSymbol R K a b) := by
  have h := congrArg Multiplicative.toAdd (dvrTame_one_eq_tameHom (R := R) (K := K) (symbol₂ a b))
  rw [tameHom_ofAdd_symbol₂, degreeOneMulEquiv_apply, toAdd_ofAdd, toAdd_ofAdd] at h
  exact h.symm

/-- Degree-$0$ evaluation of `dvrTame` on $\{a\} \in K_1^{\mathrm{M}}(K)$ via
`degreeZeroAddEquiv.symm`. -/
theorem dvrTame_symbol₁_eq (a : Kˣ) :
    dvrTame R K 0 (symbol₁ a) =
      (degreeZeroAddEquiv (IsLocalRing.ResidueField R)).symm (TauCeti.dvrAddVal R a) :=
  ((degreeZeroAddEquiv (IsLocalRing.ResidueField R)).eq_symm_apply).mpr
    (dvrTame_zero_symbol₁ a)

end DvrTameDef

end DvrExt

/-! ### Universal Property of $K_n^{\mathrm{M}}(R)$ in Arbitrary Degree -/

section UniversalDegree

/-- Construct a $\mathbb{Z}$-multilinear map from a map on tuples that vanishes at $0$ and is
additive in every coordinate. -/
def multilinearMapOfAdd {M B : Type*} [AddCommGroup M] [AddCommGroup B] {n : ℕ}
    (toFun : (Fin n → M) → B)
    (hzero : ∀ (v : Fin n → M) (i : Fin n), v i = 0 → toFun v = 0)
    (hadd : ∀ (v : Fin n → M) (i : Fin n) (a b : M),
      toFun (Function.update v i (a + b)) = toFun (Function.update v i a) +
        toFun (Function.update v i b)) :
    (Fin n → M) →ₘₗ[ℤ] B where
  toFun := toFun
  map_update_add' := fun {inst} v i a b ↦ by
    cases Subsingleton.elim inst (instDecidableEqFin n)
    exact hadd v i a b
  map_update_smul' := fun {inst} v i c a ↦ by
    cases Subsingleton.elim inst (instDecidableEqFin n)
    have hneg : ∀ x : M, toFun (Function.update v i (-x)) = -toFun (Function.update v i x) :=
      fun x ↦ eq_neg_of_add_eq_zero_left <| by
        rw [← hadd, neg_add_cancel, hzero _ i (Function.update_self i 0 v)]
    have hnat : ∀ k : ℕ, toFun (Function.update v i ((k : ℤ) • a)) =
        k • toFun (Function.update v i a) := by
      intro k
      induction k with
      | zero => simp [hzero _ i (Function.update_self i 0 v)]
      | succ k ih =>
        rw [Nat.cast_succ, add_smul, one_zsmul, hadd, ih, succ_nsmul]
    cases c with
    | ofNat k => simpa using hnat k
    | negSucc k =>
      have hk : Int.negSucc k • a = -((k + 1 : ℕ) • a) := by
        rw [Int.negSucc_eq, neg_smul]; norm_cast
      have hnat' : toFun (Function.update v i ((k + 1 : ℕ) • a)) =
          (k + 1) • toFun (Function.update v i a) := by
        simpa only [natCast_zsmul] using hnat (k + 1)
      rw [hk, hneg, hnat', RingHom.id_apply, Int.negSucc_eq, neg_smul]
      norm_cast

/-- Evaluation of `multilinearMapOfAdd` on a tuple `v : Fin n → M`. -/
@[simp, grind =] theorem multilinearMapOfAdd_apply {M B : Type*} [AddCommGroup M]
    [AddCommGroup B] {n : ℕ} (toFun : (Fin n → M) → B)
    (hzero : ∀ (v : Fin n → M) (i : Fin n), v i = 0 → toFun v = 0)
    (hadd : ∀ (v : Fin n → M) (i : Fin n) (a b : M),
      toFun (Function.update v i (a + b)) = toFun (Function.update v i a) +
        toFun (Function.update v i b))
    (v : Fin n → M) :
    multilinearMapOfAdd toFun hzero hadd v = toFun v := by
  rfl

private noncomputable def liftDegreeRaw {R B : Type*} [CommRing R] [AddCommGroup B] {n : ℕ}
    (f : (Fin n → Additive Rˣ) →ₘₗ[ℤ] B) :
    TensorAlgebra ℤ (Additive Rˣ) →ₗ[ℤ] B :=
  (PiTensorProduct.lift f).comp
    ((DirectSum.component ℤ ℕ (fun k ↦ TensorPower ℤ k (Additive Rˣ)) n).comp
      TensorAlgebra.toDirectSum.toLinearMap)

private theorem liftDegreeRaw_tprod {R B : Type*} [CommRing R] [AddCommGroup B] {n : ℕ}
    (f : (Fin n → Additive Rˣ) →ₘₗ[ℤ] B) (m : ℕ)
    (v : Fin m → Additive Rˣ) :
    liftDegreeRaw f (TensorAlgebra.tprod ℤ (Additive Rˣ) m v) =
      if h : m = n then f (v ∘ finCongr h.symm) else 0 := by
  simp only [liftDegreeRaw, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
    TensorAlgebra.toDirectSum_tensorPower_tprod, ← DirectSum.lof_eq_of ℤ]
  split_ifs with h
  · subst h
    rw [DirectSum.component.lof_self, PiTensorProduct.lift.tprod]
    rfl
  · simp [DirectSum.component.of, h]

private theorem tprod_mul_tprod {M : Type*} [AddCommGroup M]
    (i j : ℕ) (α : Fin i → M) (β : Fin j → M) :
    TensorAlgebra.tprod ℤ M i α * TensorAlgebra.tprod ℤ M j β =
      TensorAlgebra.tprod ℤ M (i + j) (Fin.append α β) := by
  simp only [TensorAlgebra.tprod_apply, ← List.prod_append]
  congr 1
  refine List.ext_getElem (by simp) fun k h₁ h₂ ↦ ?_
  rcases lt_or_ge k i with hki | hki
  · rw [List.getElem_append_left (by simpa using hki)]
    simp only [List.getElem_ofFn]
    have hidx : (⟨k, by simp only [List.length_ofFn] at h₂; exact h₂⟩ : Fin (i + j)) =
        Fin.castAdd j ⟨k, hki⟩ := Fin.ext rfl
    rw [hidx, Fin.append_left]
  · rw [List.getElem_append_right (by simpa using hki)]
    simp only [List.getElem_ofFn, List.length_ofFn]
    have hidx : (⟨k, by simp only [List.length_ofFn] at h₂; exact h₂⟩ : Fin (i + j)) =
        Fin.natAdd i ⟨k - i, by simp only [List.length_ofFn] at h₂; omega⟩ :=
      Fin.ext (by dsimp; omega)
    rw [hidx, Fin.append_right]

private theorem liftDegreeRaw_mem_steinbergIdeal {R B : Type*} [CommRing R] [AddCommGroup B] {n : ℕ}
    (f : (Fin n → Additive Rˣ) →ₘₗ[ℤ] B)
    (hf : ∀ (v : Fin n → Additive Rˣ) (i : ℕ) (hi : i + 1 < n) (u w : Rˣ),
      v ⟨i, Nat.lt_of_succ_lt hi⟩ = Additive.ofMul u →
      v ⟨i + 1, hi⟩ = Additive.ofMul w →
      (u : R) + (w : R) = 1 → f v = 0)
    {x : TensorAlgebra ℤ (Additive Rˣ)} (hx : x ∈ steinbergIdeal R) :
    liftDegreeRaw f x = 0 := by
  suffices h : ∀ a b : TensorAlgebra ℤ (Additive Rˣ), liftDegreeRaw f (a * x * b) = 0 by
    simpa only [one_mul, mul_one] using h 1 1
  rw [steinbergIdeal_def, steinbergTwoSidedIdeal_def, TwoSidedIdeal.mem_asIdeal] at hx
  induction hx using TwoSidedIdeal.span_induction with
  | mem z hz =>
    intro a b
    obtain ⟨u, w, huw, rfl⟩ := (mem_steinbergRelators_iff R).mp hz
    have h12 : TensorAlgebra.ι ℤ (Additive.ofMul u) * TensorAlgebra.ι ℤ (Additive.ofMul w) =
        TensorAlgebra.tprod ℤ (Additive Rˣ) 2 ![Additive.ofMul u, Additive.ofMul w] := by
      rw [TensorAlgebra.tprod_apply, List.ofFn_succ, List.ofFn_succ, List.ofFn_zero,
        List.prod_cons, List.prod_cons, List.prod_nil, mul_one]
      rfl
    rw [h12]
    have hbase : ∀ (i j : ℕ) (α : Fin i → Additive Rˣ) (β : Fin j → Additive Rˣ),
        liftDegreeRaw f (TensorAlgebra.tprod ℤ (Additive Rˣ) i α *
          TensorAlgebra.tprod ℤ (Additive Rˣ) 2 ![Additive.ofMul u, Additive.ofMul w] *
          TensorAlgebra.tprod ℤ (Additive Rˣ) j β) = 0 := by
      intro i j α β
      rw [tprod_mul_tprod, tprod_mul_tprod, liftDegreeRaw_tprod]
      split_ifs with h
      · refine hf _ i (by omega) u w ?_ ?_ huw
        · have hidx : finCongr h.symm ⟨i, Nat.lt_of_succ_lt (by omega : i + 1 < n)⟩ =
              Fin.castAdd j (Fin.natAdd i (0 : Fin 2)) := Fin.ext (by simp)
          simp only [Function.comp_apply, hidx, Fin.append_left, Fin.append_right]
          rfl
        · have hidx : finCongr h.symm ⟨i + 1, by omega⟩ =
              Fin.castAdd j (Fin.natAdd i (1 : Fin 2)) := Fin.ext (by simp)
          simp only [Function.comp_apply, hidx, Fin.append_left, Fin.append_right]
          rfl
      · rfl
    have hright : ∀ (i : ℕ) (α : Fin i → Additive Rˣ) (c : TensorAlgebra ℤ (Additive Rˣ)),
        liftDegreeRaw f (TensorAlgebra.tprod ℤ (Additive Rˣ) i α *
          TensorAlgebra.tprod ℤ (Additive Rˣ) 2 ![Additive.ofMul u, Additive.ofMul w] * c) = 0 := by
      intro i α c
      have hc : c = TensorAlgebra.ofDirectSum (TensorAlgebra.toDirectSum c) :=
        (TensorAlgebra.ofDirectSum_toDirectSum c).symm
      rw [hc]; generalize TensorAlgebra.toDirectSum c = dc
      induction dc using DirectSum.induction_on with
      | zero => simp
      | of j y =>
        induction y using PiTensorProduct.induction_on with
        | smul_tprod r β =>
          rw [DirectSum.of_smul ℤ, map_smul, TensorAlgebra.ofDirectSum_of_tprod, mul_smul_comm,
            LinearMap.map_smul, hbase, smul_zero]
        | add y₁ y₂ ih₁ ih₂ =>
          rw [map_add, map_add, mul_add, map_add, ih₁, ih₂, add_zero]
      | add y₁ y₂ ih₁ ih₂ => rw [map_add, mul_add, map_add, ih₁, ih₂, add_zero]
    have ha : a = TensorAlgebra.ofDirectSum (TensorAlgebra.toDirectSum a) :=
      (TensorAlgebra.ofDirectSum_toDirectSum a).symm
    rw [ha]; generalize TensorAlgebra.toDirectSum a = da
    induction da using DirectSum.induction_on with
    | zero => simp
    | of i x =>
      induction x using PiTensorProduct.induction_on with
      | smul_tprod r α =>
        rw [DirectSum.of_smul ℤ, map_smul, TensorAlgebra.ofDirectSum_of_tprod, smul_mul_assoc,
          smul_mul_assoc, LinearMap.map_smul, hright, smul_zero]
      | add x₁ x₂ ih₁ ih₂ =>
        rw [map_add, map_add, add_mul, add_mul, map_add, ih₁, ih₂, add_zero]
    | add x₁ x₂ ih₁ ih₂ => rw [map_add, add_mul, add_mul, map_add, ih₁, ih₂, add_zero]
  | zero => intro _ _; simp
  | add _ _ _ _ ih₁ ih₂ =>
    intro u₁ v₁; rw [mul_add, add_mul, map_add, ih₁ u₁ v₁, ih₂ u₁ v₁, add_zero]
  | neg _ _ ih => intro u₁ v₁; rw [mul_neg, neg_mul, map_neg, ih u₁ v₁, neg_zero]
  | left_absorb c _ _ ih => intro u₁ v₁; simpa only [mul_assoc] using ih (u₁ * c) v₁
  | right_absorb _ _ _ ih =>
    intro u₁ v₁
    simp only [mul_assoc]
    rw [← mul_assoc u₁]
    exact ih u₁ _

private noncomputable def liftDegreeAlgebra {R B : Type*} [CommRing R] [AddCommGroup B] {n : ℕ}
    (f : (Fin n → Additive Rˣ) →ₘₗ[ℤ] B)
    (hf : ∀ (v : Fin n → Additive Rˣ) (i : ℕ) (hi : i + 1 < n) (u w : Rˣ),
      v ⟨i, Nat.lt_of_succ_lt hi⟩ = Additive.ofMul u →
      v ⟨i + 1, hi⟩ = Additive.ofMul w →
      (u : R) + (w : R) = 1 → f v = 0) :
    MilnorKAlgebra R →+ B :=
  QuotientAddGroup.lift (steinbergIdeal R).toAddSubgroup (liftDegreeRaw f).toAddMonoidHom
    (fun _ hx ↦ liftDegreeRaw_mem_steinbergIdeal f hf hx)

/-- **Universal property of $K_n^{\mathrm{M}}(R)$ in arbitrary degree**: any
$\mathbb{Z}$-multilinear map $f : (\mathrm{Fin}\; n \to \mathrm{Additive}(R^\times)) \to B$
vanishing whenever two consecutive slots $i, i+1$ satisfy $(u_i : R) + (u_{i+1} : R) = 1$ descends
to an additive homomorphism $K_n^{\mathrm{M}}(R) \to_+ B$. -/
noncomputable def liftDegree {R B : Type*} [CommRing R] [AddCommGroup B] {n : ℕ}
    (f : (Fin n → Additive Rˣ) →ₘₗ[ℤ] B)
    (hf : ∀ (v : Fin n → Additive Rˣ) (i : ℕ) (hi : i + 1 < n) (u w : Rˣ),
      v ⟨i, Nat.lt_of_succ_lt hi⟩ = Additive.ofMul u →
      v ⟨i + 1, hi⟩ = Additive.ofMul w →
      (u : R) + (w : R) = 1 → f v = 0) :
    MilnorKGroup R n →+ B :=
  (liftDegreeAlgebra f hf).comp (MilnorKAlgebra.homogeneous R n).subtype.toAddMonoidHom

/-- Evaluation of `liftDegree f hf` on a symbol $\{u_0, \dots, u_{n-1}\}$. -/
@[simp, grind =] theorem liftDegree_symbol {R B : Type*} [CommRing R] [AddCommGroup B] {n : ℕ}
    (f : (Fin n → Additive Rˣ) →ₘₗ[ℤ] B)
    (hf : ∀ (v : Fin n → Additive Rˣ) (i : ℕ) (hi : i + 1 < n) (u w : Rˣ),
      v ⟨i, Nat.lt_of_succ_lt hi⟩ = Additive.ofMul u →
      v ⟨i + 1, hi⟩ = Additive.ofMul w →
      (u : R) + (w : R) = 1 → f v = 0)
    (u : Fin n → Rˣ) :
    liftDegree f hf (symbol u) = f (fun i ↦ Additive.ofMul (u i)) := by
  have hmk : (symbol u : MilnorKAlgebra R) = Ideal.Quotient.mk (steinbergIdeal R)
      (TensorAlgebra.tprod ℤ (Additive Rˣ) n fun i ↦ Additive.ofMul (u i)) := by
    rw [coe_symbol, TensorAlgebra.tprod_apply]
    have hl : (List.ofFn fun i ↦ ofUnit (u i)) =
        List.map (MilnorKAlgebra.mk R)
          (List.ofFn fun i ↦ TensorAlgebra.ι ℤ (Additive.ofMul (u i))) := by
      refine List.ext_getElem (by simp) fun k h₁ h₂ ↦ ?_
      simp [ofUnit_def]
    rw [hl, ← map_list_prod (MilnorKAlgebra.mk R), MilnorKAlgebra.mk_eq_quotientMk]
  dsimp only [liftDegree, AddMonoidHom.comp_apply, AddSubgroup.coe_subtype,
    Submodule.coe_toAddSubgroup]
  change liftDegreeAlgebra f hf (symbol u : MilnorKAlgebra R) = _
  rw [hmk]
  exact (QuotientAddGroup.lift_mk _ _ _).trans <| by
    rw [LinearMap.toAddMonoidHom_coe, liftDegreeRaw_tprod]
    simp only [↓reduceDIte, finCongr_refl, Equiv.coe_refl, Function.comp_id]

/-- Non-vacuous witness showing that `liftDegree` admits nontrivial Steinberg-compatible
multilinear maps, realized by the mod-$2$ real sign pairing $(u, v) \mapsto (-1)^{[u < 0][v < 0]}$
evaluating nontrivially on $\{-1, -1\} \in K_2^{\mathrm{M}}(\mathbb{R})$. -/
private theorem liftDegree_real_sign_witness :
    ∃ (f : (Fin 2 → Additive ℝˣ) →ₘₗ[ℤ] Additive ℤˣ)
      (hf : ∀ (v : Fin 2 → Additive ℝˣ) (i : ℕ) (hi : i + 1 < 2) (u w : ℝˣ),
        v ⟨i, Nat.lt_of_succ_lt hi⟩ = Additive.ofMul u →
        v ⟨i + 1, hi⟩ = Additive.ofMul w →
        (u : ℝ) + (w : ℝ) = 1 → f v = 0),
      liftDegree f hf (symbol₂ (-1 : ℝˣ) (-1 : ℝˣ)) ≠ 0 := by
  let g : (Fin 2 → Additive ℝˣ) → Additive ℤˣ := fun v ↦
    if ((Additive.toMul (v 0) : ℝˣ) : ℝ) < 0 ∧ ((Additive.toMul (v 1) : ℝˣ) : ℝ) < 0 then
      Additive.ofMul (-1 : ℤˣ)
    else 0
  have hzero : ∀ (v : Fin 2 → Additive ℝˣ) (i : Fin 2), v i = 0 → g v = 0 := by
    intro v i hi
    have h1not : ¬ ((1 : ℝ) < 0) := by norm_num
    fin_cases i
    · have hv0 : v 0 = 0 := hi
      simp [g, hv0, h1not]
    · have hv1 : v 1 = 0 := hi
      simp [g, hv1, h1not]
  have hadd : ∀ (v : Fin 2 → Additive ℝˣ) (i : Fin 2) (a b : Additive ℝˣ),
      g (Function.update v i (a + b)) =
        g (Function.update v i a) + g (Function.update v i b) := by
    intro v i a b
    have hmul_lt (x y : ℝˣ) :
        ((x * y : ℝˣ) : ℝ) < 0 ↔ ((x : ℝ) < 0 ↔ ¬ (y : ℝ) < 0) := by
      rw [Units.val_mul]
      rcases lt_trichotomy (x : ℝ) 0 with hx | hx | hx
      · rcases lt_trichotomy (y : ℝ) 0 with hy | hy | hy
        · simp [hx, hy, not_lt.mpr (mul_pos_of_neg_of_neg hx hy).le]
        · exact absurd hy y.ne_zero
        · simp [hx, hy.not_gt, mul_neg_of_neg_of_pos hx hy]
      · exact absurd hx x.ne_zero
      · rcases lt_trichotomy (y : ℝ) 0 with hy | hy | hy
        · simp [hx.not_gt, hy, mul_neg_of_pos_of_neg hx hy]
        · exact absurd hy y.ne_zero
        · simp [hx.not_gt, hy.not_gt, not_lt.mpr (mul_pos hx hy).le]
    fin_cases i
    · change g (Function.update v 0 (a + b)) =
        g (Function.update v 0 a) + g (Function.update v 0 b)
      dsimp only [g]
      simp only [Function.update_self, Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0),
        toMul_add, hmul_lt]
      by_cases ha : ((Additive.toMul a : ℝˣ) : ℝ) < 0 <;>
        by_cases hb : ((Additive.toMul b : ℝˣ) : ℝ) < 0 <;>
        by_cases hv : ((Additive.toMul (v 1) : ℝˣ) : ℝ) < 0 <;>
        simp [ha, hb, hv, ← ofMul_mul]
    · change g (Function.update v 1 (a + b)) =
        g (Function.update v 1 a) + g (Function.update v 1 b)
      dsimp only [g]
      simp only [Function.update_self, Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1),
        toMul_add, hmul_lt]
      by_cases ha : ((Additive.toMul a : ℝˣ) : ℝ) < 0 <;>
        by_cases hb : ((Additive.toMul b : ℝˣ) : ℝ) < 0 <;>
        by_cases hv : ((Additive.toMul (v 0) : ℝˣ) : ℝ) < 0 <;>
        simp [ha, hb, hv, ← ofMul_mul]
  let f := multilinearMapOfAdd g hzero hadd
  refine ⟨f, ?_, ?_⟩
  · intro v i hi u w hu hw huw
    obtain rfl : i = 0 := by omega
    have hu' : Additive.toMul (v 0) = u := by simpa using congrArg Additive.toMul hu
    have hw' : Additive.toMul (v 1) = w := by simpa using congrArg Additive.toMul hw
    change g v = 0
    simp only [g, hu', hw', ite_eq_right_iff]
    rintro ⟨h1, h2⟩
    linarith
  · have hsym : symbol₂ (-1 : ℝˣ) (-1 : ℝˣ) = symbol ![-1, -1] := by
      ext
      simp [coe_symbol₂]
    rw [hsym, liftDegree_symbol]
    change g (fun i ↦ Additive.ofMul (![-1, -1] i)) ≠ 0
    simp [g]

end UniversalDegree

end PaperLib.MilnorK
