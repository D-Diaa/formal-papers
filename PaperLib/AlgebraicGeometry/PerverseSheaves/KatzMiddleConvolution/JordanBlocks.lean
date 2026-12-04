module

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Nilpotent Jordan Chain Bases, Centralizer Dimension, and Conjugacy

This module establishes the nilpotent core of Jordan normal form theory over an arbitrary field `E`:

* Inductive construction of Jordan chain bases for nilpotent endomorphisms;
* Exact kernel power dimensions $\dim_E \ker(N^m) = \sum_j \min(\ell_j, m)$ and block counts
  $b_m(N) = \dim_E \ker(N^{m+1}) - \dim_E \ker(N^m)$;
* Exact nilpotent centralizer dimension formula
  $\dim_E Z(N) = \sum_{m < \dim_E W} b_m(N)^2$ (`finrank_endCentralizer_eq_sum_of_isNilpotent`);
* Conjugacy of nilpotent endomorphisms with equal kernel power dimensions
  (`endConjugate_of_nilpotent_of_kerPowDim_eq`).

## References

* M. Dettweiler and S. Reiter (2000), *An algorithm of Katz and its application to the inverse
  Galois problem*, J. Symbolic Comput. 30 (6), 761–798, DOI `10.1006/jsco.2000.0382`.
* H. Völklein (2001), *The braid group and linear rigidity*, Geom. Dedicata 84, 135–150,
  DOI `10.1023/A:1010394025558`.
-/

public noncomputable section

open Finset

namespace PaperLib.AlgebraicGeometry.PerverseSheaves

/-! ### 1. Kernel Power Dimensions, Block Counts, and Endomorphism Centralizer -/

/-- Dimension of $\ker(f^m)$ for an endomorphism `f : Module.End E V`. -/
@[expose]
def kerPowDim {E V : Type*} [Field E] [AddCommGroup V] [Module E V]
    (f : Module.End E V) (m : ℕ) : ℕ :=
  Module.finrank E (LinearMap.ker (f ^ m))

/-- Unfolding identity for `kerPowDim`. -/
theorem kerPowDim_eq_finrank_ker {E V : Type*} [Field E] [AddCommGroup V] [Module E V]
    (f : Module.End E V) (m : ℕ) :
    kerPowDim f m = Module.finrank E (LinearMap.ker (f ^ m)) := rfl

/-- Number of Jordan blocks of size `≥ m + 1` for `f`:
$b_m(f) = \dim_E \ker(f^{m+1}) - \dim_E \ker(f^m)$. -/
@[expose]
def jordanBlockCount {E V : Type*} [Field E] [AddCommGroup V] [Module E V]
    (f : Module.End E V) (m : ℕ) : ℕ :=
  kerPowDim f (m + 1) - kerPowDim f m

/-- Unfolding identity for `jordanBlockCount`. -/
theorem jordanBlockCount_eq_sub {E V : Type*} [Field E] [AddCommGroup V] [Module E V]
    (f : Module.End E V) (m : ℕ) :
    jordanBlockCount f m = kerPowDim f (m + 1) - kerPowDim f m := rfl

/-- The centralizer $\{X \in \mathrm{End}_E(V) \mid X f = f X\}$ of an endomorphism `f`. -/
@[expose]
def endCentralizer {E V : Type*} [Field E] [AddCommGroup V] [Module E V]
    (f : Module.End E V) : Submodule E (Module.End E V) where
  carrier := {X | X * f = f * X}
  zero_mem' := by simp
  add_mem' {X Y} hX hY := by
    change (X + Y) * f = f * (X + Y)
    rw [add_mul, mul_add, hX, hY]
  smul_mem' c {X} hX := by
    change (c • X) * f = f * (c • X)
    rw [smul_mul_assoc, mul_smul_comm, hX]

@[simp]
theorem mem_endCentralizer_iff {E V : Type*} [Field E] [AddCommGroup V] [Module E V]
    {f X : Module.End E V} :
    X ∈ endCentralizer f ↔ X * f = f * X := Iff.rfl

/-- Conjugacy of two linear endomorphisms via a linear equivalence. -/
@[expose]
def EndConjugate {E V₁ V₂ : Type*} [Field E]
    [AddCommGroup V₁] [Module E V₁] [AddCommGroup V₂] [Module E V₂]
    (f₁ : Module.End E V₁) (f₂ : Module.End E V₂) : Prop :=
  ∃ e : V₁ ≃ₗ[E] V₂, e.toLinearMap.comp f₁ = f₂.comp e.toLinearMap

theorem EndConjugate.symm {E V₁ V₂ : Type*} [Field E]
    [AddCommGroup V₁] [Module E V₁] [AddCommGroup V₂] [Module E V₂]
    {f₁ : Module.End E V₁} {f₂ : Module.End E V₂} (h : EndConjugate f₁ f₂) :
    EndConjugate f₂ f₁ := by
  obtain ⟨e, he⟩ := h
  refine ⟨e.symm, ?_⟩
  ext x
  have h1 := congrArg (fun φ ↦ e.symm (φ (e.symm x))) he
  simpa using h1.symm

theorem EndConjugate.trans {E V₁ V₂ V₃ : Type*} [Field E]
    [AddCommGroup V₁] [Module E V₁] [AddCommGroup V₂] [Module E V₂]
    [AddCommGroup V₃] [Module E V₃]
    {f₁ : Module.End E V₁} {f₂ : Module.End E V₂} {f₃ : Module.End E V₃}
    (h₁ : EndConjugate f₁ f₂) (h₂ : EndConjugate f₂ f₃) :
    EndConjugate f₁ f₃ := by
  obtain ⟨e₁, he₁⟩ := h₁
  obtain ⟨e₂, he₂⟩ := h₂
  refine ⟨e₁.trans e₂, ?_⟩
  ext x
  have h1 := congrArg (fun φ ↦ e₂ (φ x)) he₁
  have h2 := congrArg (fun φ ↦ φ (e₁ x)) he₂
  simpa using h1.trans h2

theorem kerPowDim_zero {E V : Type*} [Field E] [AddCommGroup V] [Module E V]
    (f : Module.End E V) : kerPowDim f 0 = 0 := by
  rw [kerPowDim, pow_zero, Module.End.one_eq_id, LinearMap.ker_id, finrank_bot]

theorem kerPowDim_mono {E V : Type*} [Field E] [AddCommGroup V] [Module E V]
    [FiniteDimensional E V] (f : Module.End E V) {m n : ℕ} (h : m ≤ n) :
    kerPowDim f m ≤ kerPowDim f n := by
  apply Submodule.finrank_mono
  intro x hx
  rw [LinearMap.mem_ker] at hx ⊢
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [add_comm, pow_add, mul_apply_eq_comp, hx, map_zero]

theorem EndConjugate.kerPowDim_eq {E V₁ V₂ : Type*} [Field E]
    [AddCommGroup V₁] [Module E V₁] [AddCommGroup V₂] [Module E V₂]
    {f₁ : Module.End E V₁} {f₂ : Module.End E V₂}
    (h : EndConjugate f₁ f₂) (m : ℕ) :
    kerPowDim f₁ m = kerPowDim f₂ m := by
  obtain ⟨e, he⟩ := h
  have hpow : ∀ n : ℕ, e.toLinearMap.comp (f₁ ^ n) = (f₂ ^ n).comp e.toLinearMap := by
    intro n
    induction n with
    | zero => ext x; simp
    | succ n ih =>
      ext x
      have h1 := congrArg (fun φ ↦ φ (f₁ x)) ih
      have h2 := congrArg (fun φ ↦ (f₂ ^ n) (φ x)) he
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at h1 h2 ⊢
      rw [pow_succ, pow_succ, mul_apply_eq_comp, mul_apply_eq_comp, h1, h2]
  let eqv : LinearMap.ker (f₁ ^ m) ≃ₗ[E] LinearMap.ker (f₂ ^ m) :=
    { toFun := fun x ↦ ⟨e x.1, by
        rw [LinearMap.mem_ker]
        have hx := congrArg (fun φ ↦ φ x.1) (hpow m)
        simpa [LinearMap.mem_ker.mp x.2] using hx.symm⟩
      invFun := fun y ↦ ⟨e.symm y.1, by
        rw [LinearMap.mem_ker]
        apply e.injective
        have hy := congrArg (fun φ ↦ φ (e.symm y.1)) (hpow m)
        simpa [LinearMap.mem_ker.mp y.2] using hy⟩
      map_add' := fun _ _ ↦ by ext; simp
      map_smul' := fun _ _ ↦ by ext; simp
      left_inv := fun _ ↦ by ext; simp
      right_inv := fun _ ↦ by ext; simp }
  exact eqv.finrank_eq

theorem EndConjugate.shift {E V₁ V₂ : Type*} [Field E]
    [AddCommGroup V₁] [Module E V₁] [AddCommGroup V₂] [Module E V₂]
    {f₁ : Module.End E V₁} {f₂ : Module.End E V₂}
    (h : EndConjugate f₁ f₂) (c : E) :
    EndConjugate (f₁ - c • 1) (f₂ - c • 1) := by
  obtain ⟨e, he⟩ := h
  refine ⟨e, ?_⟩
  ext x
  have hx := congrArg (fun φ ↦ φ x) he
  simpa [Module.End.one_eq_id] using congrArg (· - c • e x) hx

theorem EndConjugate.finrank_endCentralizer_eq {E V₁ V₂ : Type*} [Field E]
    [AddCommGroup V₁] [Module E V₁] [AddCommGroup V₂] [Module E V₂]
    {f₁ : Module.End E V₁} {f₂ : Module.End E V₂}
    (h : EndConjugate f₁ f₂) :
    Module.finrank E (endCentralizer f₁) = Module.finrank E (endCentralizer f₂) := by
  obtain ⟨e, he⟩ := h
  have hconj : e.conj f₁ = f₂ := by
    ext x
    have hx := congrArg (fun φ ↦ φ (e.symm x)) he
    simpa [LinearEquiv.conj_apply] using hx
  have hconj_mul : ∀ (A B : Module.End E V₁), e.conj (A * B) = e.conj A * e.conj B := by
    intro A B; ext x; simp [LinearEquiv.conj_apply, mul_apply_eq_comp]
  have hconj_symm_mul : ∀ (A B : Module.End E V₂),
      e.symm.conj (A * B) = e.symm.conj A * e.symm.conj B := by
    intro A B; ext x; simp [LinearEquiv.conj_apply, mul_apply_eq_comp]
  let eqv : endCentralizer f₁ ≃ₗ[E] endCentralizer f₂ :=
    { toFun := fun X ↦ ⟨e.conj X.1, by
        rw [mem_endCentralizer_iff, ← hconj, ← hconj_mul, ← hconj_mul, X.2]⟩
      invFun := fun Y ↦ ⟨e.symm.conj Y.1, by
        rw [mem_endCentralizer_iff]
        have hf₁ : f₁ = e.symm.conj f₂ := by
          rw [← hconj]; ext x; simp [LinearEquiv.conj_apply]
        rw [hf₁, ← hconj_symm_mul, ← hconj_symm_mul, Y.2]⟩
      map_add' := fun _ _ ↦ by ext; simp
      map_smul' := fun _ _ ↦ by ext; simp
      left_inv := fun X ↦ by ext x; simp [LinearEquiv.conj_apply]
      right_inv := fun Y ↦ by ext x; simp [LinearEquiv.conj_apply] }
  exact eqv.finrank_eq

theorem endCentralizer_sub_smul_one {E V : Type*} [Field E] [AddCommGroup V] [Module E V]
    (f : Module.End E V) (c : E) :
    endCentralizer (f - c • 1) = endCentralizer f := by
  ext X
  simp only [mem_endCentralizer_iff, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc,
    mul_one, one_mul, sub_left_inj]

theorem endCentralizer_smul_unit {E V : Type*} [Field E] [AddCommGroup V] [Module E V]
    (f : Module.End E V) (c : Eˣ) :
    endCentralizer ((c : E) • f) = endCentralizer f := by
  ext X
  simp only [mem_endCentralizer_iff, mul_smul_comm, smul_mul_assoc]
  constructor
  · intro h
    have := congrArg ((c⁻¹ : Eˣ) • ·) h
    simpa [Units.smul_def, smul_smul] using this
  · intro h; rw [h]

theorem endCentralizer_inv {E V : Type*} [Field E] [AddCommGroup V] [Module E V]
    (f : Module.End E V) (g : Module.End E V) (hfg : f * g = 1) (hgf : g * f = 1) :
    endCentralizer g = endCentralizer f := by
  ext X
  simp only [mem_endCentralizer_iff]
  constructor
  · intro h
    calc X * f = (f * g) * (X * f) := by rw [hfg, one_mul]
      _ = f * (g * X) * f := by simp only [mul_assoc]
      _ = f * (X * g) * f := by rw [← h]
      _ = f * X * (g * f) := by simp only [mul_assoc]
      _ = f * X := by rw [hgf, mul_one]
  · intro h
    calc X * g = (g * f) * (X * g) := by rw [hgf, one_mul]
      _ = g * (f * X) * g := by simp only [mul_assoc]
      _ = g * (X * f) * g := by rw [← h]
      _ = g * X * (f * g) := by simp only [mul_assoc]
      _ = g * X := by rw [hfg, mul_one]

/-! ### 2. Nilpotent Jordan Chain Basis Construction -/

/-- A Jordan chain basis for a nilpotent endomorphism `N : Module.End E W`. -/
private structure JordanChainData {E W : Type*} [Field E] [AddCommGroup W] [Module E W]
    (N : Module.End E W) where
  k : ℕ
  len : Fin k → ℕ
  hlen : ∀ j, 1 ≤ len j
  head : Fin k → W
  hkill : ∀ j, (N ^ len j) (head j) = 0
  basis : Module.Basis (Σ j : Fin k, Fin (len j)) E W
  hbasis : ∀ j t, basis ⟨j, t⟩ = (N ^ t.1) (head j)

private lemma nilpotent_range_lt_top {E W : Type*} [Field E] [AddCommGroup W] [Module E W]
    {N : Module.End E W} (hN : IsNilpotent N)
    (hpos : 0 < Module.finrank E W) :
    LinearMap.range N < ⊤ := by
  obtain ⟨d, hd⟩ := hN
  by_contra htop
  rw [lt_top_iff_ne_top, not_not] at htop
  have hsurj : Function.Surjective N := LinearMap.range_eq_top.mp htop
  have hpow_surj : ∀ m : ℕ, Function.Surjective (N ^ m) := by
    intro m
    induction m with
    | zero => exact Function.surjective_id
    | succ m ih =>
      have : ⇑(N ^ (m + 1)) = ⇑(N ^ m) ∘ ⇑N := by
        ext x; rw [pow_succ, mul_apply_eq_comp]; rfl
      rw [this]
      exact ih.comp hsurj
  have hnt : Nontrivial W := Module.nontrivial_of_finrank_pos hpos
  obtain ⟨x, hx⟩ := exists_ne (0 : W)
  obtain ⟨y, hy⟩ := hpow_surj d x
  rw [hd, LinearMap.zero_apply] at hy
  exact hx hy.symm

private lemma exists_jordanChainData_aux {E : Type*} [Field E] :
    ∀ n : ℕ, ∀ {W : Type*} [AddCommGroup W] [Module E W] [FiniteDimensional E W]
      (N : Module.End E W), IsNilpotent N → Module.finrank E W ≤ n →
      Nonempty (JordanChainData N)
  | 0, W, _, _, _, N, _, hle => by
    have h0 : Module.finrank E W = 0 := Nat.le_zero.mp hle
    have hsub : Subsingleton W := Module.finrank_zero_iff.mp h0
    let b : Module.Basis (Σ j : Fin 0, Fin (Fin.elim0 j)) E W :=
      Module.Basis.mk (v := fun x ↦ Fin.elim0 x.1)
        (by rw [linearIndependent_iff]; intro l _; ext x; exact Fin.elim0 x.1)
        (by intro w _; rw [Subsingleton.elim w 0]; exact Submodule.zero_mem _)
    exact ⟨⟨0, Fin.elim0, fun j ↦ Fin.elim0 j, Fin.elim0, fun j ↦ Fin.elim0 j, b,
      fun j ↦ Fin.elim0 j⟩⟩
  | n + 1, W, _, _, _, N, hN, hle => by
    by_cases h0 : Module.finrank E W = 0
    · exact exists_jordanChainData_aux 0 N hN (by omega)
    · have hpos : 0 < Module.finrank E W := Nat.pos_of_ne_zero h0
      let U : Submodule E W := LinearMap.range N
      have hU_lt : U < ⊤ := nilpotent_range_lt_top hN hpos
      have hU_fin_lt : Module.finrank E U < Module.finrank E W :=
        Submodule.finrank_lt hU_lt.ne
      have hN_maps : ∀ x ∈ U, N x ∈ U := fun x _ ↦ LinearMap.mem_range_self N x
      let NU : Module.End E U := N.restrict hN_maps
      have hNU_pow : ∀ (m : ℕ) (x : U), ((NU ^ m) x).1 = (N ^ m) x.1 := by
        intro m
        induction m with
        | zero => intro x; rfl
        | succ m ih =>
          intro x
          simp only [pow_succ, mul_apply_eq_comp, ih]
          rfl
      have hNU_nilp : IsNilpotent NU := by
        obtain ⟨d, hd⟩ := hN
        refine ⟨d, ?_⟩
        ext x
        simp only [LinearMap.zero_apply, Submodule.coe_zero, hNU_pow, hd]
      obtain ⟨D⟩ := exists_jordanChainData_aux n NU hNU_nilp (by omega)
      have hpre : ∀ j : Fin D.k, ∃ v : W, N v = (D.head j).1 := fun j ↦ (D.head j).2
      choose v hv using hpre
      -- Complement of `ker N ⊓ U` inside `ker N`
      let K : Submodule E W := LinearMap.ker N
      let KU : Submodule E K := (K ⊓ U).comap K.subtype
      obtain ⟨K1, hK1⟩ := Submodule.exists_isCompl KU
      let bK1 := Module.finBasis E K1
      let s := Module.finrank E K1
      let w : Fin s → W := fun i ↦ (bK1 i).1.1
      have hw_ker : ∀ i : Fin s, N (w i) = 0 := fun i ↦ (bK1 i).1.2
      -- Basis of `K ⊓ U` consists of the chain-bottoms `N^(len j - 1) (D.head j)`
      let botU : Fin D.k → U := fun j ↦
        D.basis ⟨j, ⟨D.len j - 1, Nat.sub_lt (D.hlen j) one_pos⟩⟩
      have hbotU_ker : ∀ j : Fin D.k, N (botU j).1 = 0 := by
        intro j
        have h1 : (botU j).1 = (N ^ (D.len j - 1)) (D.head j).1 := by
          simp only [botU, D.hbasis, hNU_pow]
        rw [h1, ← mul_apply_eq_comp, ← pow_succ', Nat.sub_add_cancel (D.hlen j), ← hNU_pow,
          D.hkill j, Submodule.coe_zero]
      have hKU_span : K ⊓ U = Submodule.span E (Set.range (fun j ↦ (botU j).1)) := by
        apply le_antisymm
        · rintro x ⟨hxK, hxU⟩
          let xu : U := ⟨x, hxU⟩
          have hdecomp := (D.basis.sum_repr xu).symm
          have hNx : NU xu = 0 := Subtype.ext (LinearMap.mem_ker.mp hxK)
          have hcoef : ∀ (j : Fin D.k) (t : Fin (D.len j)), t.1 + 1 < D.len j →
              D.basis.repr xu ⟨j, t⟩ = 0 := by
            intro j t ht
            have hsum0 : ∑ p : Σ j' : Fin D.k, Fin (D.len j'),
                D.basis.repr xu p • NU (D.basis p) = 0 := by
              calc ∑ p, D.basis.repr xu p • NU (D.basis p)
                  = ∑ p, NU (D.basis.repr xu p • D.basis p) :=
                    Finset.sum_congr rfl fun _ _ ↦ (map_smul NU _ _).symm
                _ = NU (∑ p, D.basis.repr xu p • D.basis p) := (map_sum ..).symm
                _ = NU xu := by rw [← hdecomp]
                _ = 0 := hNx
            have hstep : ∀ p : Σ j' : Fin D.k, Fin (D.len j'),
                NU (D.basis p) =
                  if h : p.2.1 + 1 < D.len p.1 then D.basis ⟨p.1, ⟨p.2.1 + 1, h⟩⟩ else 0 := by
              rintro ⟨j', t'⟩
              rw [D.hbasis]
              split_ifs with hlt
              · rw [D.hbasis, ← mul_apply_eq_comp, ← pow_succ']
              · dsimp only at hlt
                have ht'lt := t'.2
                have heq : t'.1 + 1 = D.len j' := by omega
                rw [← mul_apply_eq_comp, ← pow_succ', heq, D.hkill j']
            let f : (Σ j' : Fin D.k, Fin (D.len j')) → E := fun q ↦
              if h : 0 < q.2.1 then
                D.basis.repr xu ⟨q.1, ⟨q.2.1 - 1, by omega⟩⟩
              else 0
            let g : (Σ j' : Fin D.k, Fin (D.len j')) → U := fun p ↦
              if h : p.2.1 + 1 < D.len p.1 then
                D.basis.repr xu p • D.basis ⟨p.1, ⟨p.2.1 + 1, h⟩⟩
              else 0
            have hlin : ∑ q : Σ j' : Fin D.k, Fin (D.len j'), f q • D.basis q = 0 := by
              rw [← hsum0]
              have h1 :
                  ∑ p : Σ j' : Fin D.k, Fin (D.len j'),
                    D.basis.repr xu p • NU (D.basis p) =
                  ∑ p ∈ univ.filter (fun p : Σ j' : Fin D.k, Fin (D.len j') ↦
                      p.2.1 + 1 < D.len p.1), g p := by
                rw [Finset.sum_filter]
                refine Finset.sum_congr rfl fun p _ ↦ ?_
                rw [hstep p]
                simp only [g]
                split_ifs <;> simp
              rw [h1]
              have h2 :
                  ∑ q : Σ j' : Fin D.k, Fin (D.len j'), f q • D.basis q =
                  ∑ q ∈ univ.filter (fun q : Σ j' : Fin D.k, Fin (D.len j') ↦ 0 < q.2.1),
                    f q • D.basis q := by
                rw [Finset.sum_filter]
                refine Finset.sum_congr rfl fun q _ ↦ ?_
                split_ifs with hq
                · rfl
                · simp [f, hq]
              rw [h2]
              refine Finset.sum_bij (fun q hq ↦ ⟨q.1, ⟨q.2.1 - 1, by
                  simp only [mem_filter, mem_univ, true_and] at hq; omega⟩⟩) ?_ ?_ ?_ ?_
              · intro q hq
                simp only [mem_filter, mem_univ, true_and] at hq ⊢
                have hq2 := q.2.2
                omega
              · intro q₁ hq₁ q₂ hq₂ heq
                simp only [mem_filter, mem_univ, true_and] at hq₁ hq₂
                cases q₁ with | mk j₁ t₁ =>
                cases q₂ with | mk j₂ t₂ =>
                dsimp only at hq₁ hq₂
                simp only [Sigma.mk.inj_iff] at heq
                rcases heq with ⟨rfl, ht'⟩
                congr 1
                have hval : t₁.1 - 1 = t₂.1 - 1 := by
                  simpa using congrArg Fin.val (eq_of_heq ht')
                have ht₁ := t₁.2
                have ht₂ := t₂.2
                exact Fin.ext (by omega)
              · intro p hp
                simp only [mem_filter, mem_univ, true_and] at hp
                refine ⟨⟨p.1, ⟨p.2.1 + 1, hp⟩⟩, by simp, ?_⟩
                ext <;> simp
              · intro q hq
                simp only [mem_filter, mem_univ, true_and] at hq
                have hq2 := q.2.2
                have hlt : q.2.1 - 1 + 1 < D.len q.1 := by omega
                simp only [f, g, hq, hlt, ↓reduceDIte]
                congr 2
                ext
                · rfl
                · simp [Nat.sub_add_cancel hq]
            have hf0 := D.basis.linearIndependent
            rw [Fintype.linearIndependent_iff] at hf0
            have hq0 := hf0 f hlin ⟨j, ⟨t.1 + 1, ht⟩⟩
            simpa [f] using hq0
          have hx_eq : x = ∑ j : Fin D.k,
              D.basis.repr xu ⟨j, ⟨D.len j - 1, Nat.sub_lt (D.hlen j) one_pos⟩⟩ •
                (botU j).1 := by
            have hxu : xu = ∑ j : Fin D.k,
                D.basis.repr xu ⟨j, ⟨D.len j - 1, Nat.sub_lt (D.hlen j) one_pos⟩⟩ •
                  botU j := by
              conv_lhs => rw [hdecomp, Fintype.sum_sigma]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [Finset.sum_eq_single ⟨D.len j - 1, Nat.sub_lt (D.hlen j) one_pos⟩]
              · intro t _ ht
                have hlt : t.1 + 1 < D.len j := by
                  have hne : t.1 ≠ D.len j - 1 := fun h ↦ ht (Fin.ext h)
                  have ht2 := t.2
                  omega
                rw [hcoef j t hlt, zero_smul]
              · intro h; exact absurd (mem_univ _) h
            simpa [Submodule.coe_sum] using congrArg Subtype.val hxu
          rw [hx_eq]
          exact Submodule.sum_mem _ fun j _ ↦
            Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
        · rw [Submodule.span_le]
          rintro _ ⟨j, rfl⟩
          exact ⟨LinearMap.mem_ker.mpr (hbotU_ker j), (botU j).2⟩
      have hbotU_li : LinearIndependent E (fun j : Fin D.k ↦ (botU j).1) := by
        have hli : LinearIndependent E botU :=
          D.basis.linearIndependent.comp
            (fun j : Fin D.k ↦ (⟨j, ⟨D.len j - 1, Nat.sub_lt (D.hlen j) one_pos⟩⟩ :
              Σ j' : Fin D.k, Fin (D.len j')))
            (fun j₁ j₂ h ↦ by simpa using congrArg Sigma.fst h)
        exact hli.map' U.subtype (Submodule.ker_subtype U)
      -- Assemble the new chains of length `len'` and heads `head'`
      let k' := D.k + s
      let len' : Fin k' → ℕ :=
        Fin.append (fun j ↦ D.len j + 1) (fun _ ↦ 1)
      have hlen' : ∀ j : Fin k', 1 ≤ len' j := by
        intro j
        refine Fin.addCases (fun j₁ ↦ ?_) (fun j₂ ↦ ?_) j
        · simp only [len', Fin.append_left]; omega
        · simp only [len', Fin.append_right]; omega
      let head' : Fin k' → W := Fin.append v w
      have hhead'_pow : ∀ (j : Fin D.k) (t : ℕ),
          (N ^ (t + 1)) (v j) = ((NU ^ t) (D.head j)).1 := by
        intro j t
        rw [hNU_pow, pow_succ, mul_apply_eq_comp, hv j]
      have hkill' : ∀ j : Fin k', (N ^ len' j) (head' j) = 0 := by
        intro j
        refine Fin.addCases (fun j₁ ↦ ?_) (fun j₂ ↦ ?_) j
        · simp only [len', head', Fin.append_left, hhead'_pow, D.hkill j₁, Submodule.coe_zero]
        · simp only [len', head', Fin.append_right, pow_one, hw_ker j₂]
      let vecs : (Σ j : Fin k', Fin (len' j)) → W := fun p ↦ (N ^ p.2.1) (head' p.1)
      have hvecs_li : LinearIndependent E vecs := by
        rw [Fintype.linearIndependent_iff]
        intro c hc
        have hcN : N (∑ p : Σ j : Fin k', Fin (len' j), c p • vecs p) = 0 := by
          rw [hc, map_zero]
        rw [map_sum] at hcN
        have hstep_c : ∀ (j : Fin D.k) (t : Fin (D.len j)),
            c ⟨Fin.castAdd s j, ⟨t.1, by simp only [len', Fin.append_left]; omega⟩⟩ = 0 := by
          let cU : (Σ j : Fin D.k, Fin (D.len j)) → E := fun p ↦
            c ⟨Fin.castAdd s p.1, ⟨p.2.1, by simp only [len', Fin.append_left]; omega⟩⟩
          have hsumU : ∑ p : Σ j : Fin D.k, Fin (D.len j), cU p • D.basis p = 0 := by
            apply Subtype.ext
            rw [Submodule.coe_sum, Submodule.coe_zero, ← hcN]
            rw [Fintype.sum_sigma, Fintype.sum_sigma, Fin.sum_univ_add]
            have hright0 :
                ∑ i : Fin s, ∑ t : Fin (len' (Fin.natAdd D.k i)),
                  N (c ⟨Fin.natAdd D.k i, t⟩ • vecs ⟨Fin.natAdd D.k i, t⟩) = 0 := by
              refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun t _ ↦ ?_
              have ht0 : t.1 = 0 := by
                have := t.2; simp only [len', Fin.append_right] at this; omega
              simp only [vecs, ht0, pow_zero, one_apply_eq_self, map_smul, head',
                Fin.append_right, hw_ker i, smul_zero]
            rw [hright0, add_zero]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            have hcast : len' (Fin.castAdd s j) = D.len j + 1 := by
              simp [len', Fin.append_left]
            let f_inner : Fin (D.len j + 1) → W := fun t ↦
              N (c ⟨Fin.castAdd s j, ⟨t.1, by have := t.2; omega⟩⟩ •
                vecs ⟨Fin.castAdd s j, ⟨t.1, by have := t.2; omega⟩⟩)
            have hrew :
                ∑ t : Fin (len' (Fin.castAdd s j)),
                  N (c ⟨Fin.castAdd s j, t⟩ • vecs ⟨Fin.castAdd s j, t⟩) =
                ∑ t : Fin (D.len j + 1), f_inner t := by
              refine Finset.sum_bij (fun t _ ↦ ⟨t.1, by have := t.2; omega⟩)
                (fun _ _ ↦ mem_univ _)
                (fun t₁ _ t₂ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
                (fun t _ ↦ ⟨⟨t.1, by have := t.2; omega⟩, mem_univ _, Fin.ext rfl⟩)
                (fun t _ ↦ rfl)
            rw [hrew, Fin.sum_univ_castSucc]
            have hlast : f_inner (Fin.last (D.len j)) = 0 := by
              simp only [f_inner, Fin.val_last, vecs, map_smul, head', Fin.append_left]
              rw [← mul_apply_eq_comp, ← pow_succ', hhead'_pow, D.hkill j, Submodule.coe_zero,
                smul_zero]
            rw [hlast, add_zero]
            refine Finset.sum_congr rfl fun t _ ↦ ?_
            simp only [f_inner, Fin.val_castSucc, vecs, map_smul, head', Fin.append_left,
              SetLike.val_smul, D.hbasis, cU]
            rw [← mul_apply_eq_comp, ← pow_succ', hhead'_pow]
          have hli := D.basis.linearIndependent
          rw [Fintype.linearIndependent_iff] at hli
          exact fun j t ↦ hli cU hsumU ⟨j, t⟩
        -- Substitute `hstep_c` back into `hc`: only `botU` and `w` terms remain
        have hrem :
            (∑ j : Fin D.k,
              c ⟨Fin.castAdd s j, ⟨D.len j, by simp [len', Fin.append_left]⟩⟩ • (botU j).1) +
            (∑ i : Fin s,
              c ⟨Fin.natAdd D.k i, ⟨0, by simp [len', Fin.append_right]⟩⟩ • w i) = 0 := by
          rw [← hc, Fintype.sum_sigma, Fin.sum_univ_add]
          congr 1
          · refine Finset.sum_congr rfl fun j _ ↦ ?_
            have hcast : len' (Fin.castAdd s j) = D.len j + 1 := by
              simp [len', Fin.append_left]
            rw [Finset.sum_eq_single ⟨D.len j, by omega⟩]
            · simp only [vecs, head', Fin.append_left, botU, D.hbasis]
              congr 1
              have hlen_eq : D.len j = (D.len j - 1) + 1 := (Nat.sub_add_cancel (D.hlen j)).symm
              conv_rhs => rw [hlen_eq]
              exact (hhead'_pow j (D.len j - 1)).symm
            · intro t _ ht
              have hlt : t.1 < D.len j := by
                have hne : t.1 ≠ D.len j := fun h ↦ ht (Fin.ext h)
                have ht2 := t.2
                omega
              have hc0 := hstep_c j ⟨t.1, hlt⟩
              rw [hc0, zero_smul]
            · intro h; exact absurd (mem_univ _) h
          · refine Finset.sum_congr rfl fun i _ ↦ ?_
            have hcast : len' (Fin.natAdd D.k i) = 1 := by simp [len', Fin.append_right]
            rw [Finset.sum_eq_single ⟨0, by omega⟩]
            · simp [vecs, head', Fin.append_right, w]
            · intro t _ ht
              have ht2 := t.2
              have ht0 : t.1 = 0 := by omega
              exact absurd (Fin.ext ht0) ht
            · intro h; exact absurd (mem_univ _) h
        let x₁ : W := ∑ j : Fin D.k,
          c ⟨Fin.castAdd s j, ⟨D.len j, by simp [len', Fin.append_left]⟩⟩ • (botU j).1
        let x₂ : W := ∑ i : Fin s,
          c ⟨Fin.natAdd D.k i, ⟨0, by simp [len', Fin.append_right]⟩⟩ • w i
        have hx₁_K : x₁ ∈ K := Submodule.sum_mem _ fun j _ ↦
          Submodule.smul_mem _ _ (LinearMap.mem_ker.mpr (hbotU_ker j))
        have hx₁_KU : (⟨x₁, hx₁_K⟩ : K) ∈ KU := by
          change x₁ ∈ K ⊓ U
          rw [hKU_span]
          exact Submodule.sum_mem _ fun j _ ↦
            Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
        have hx₂_K : x₂ ∈ K := Submodule.sum_mem _ fun i _ ↦
          Submodule.smul_mem _ _ (LinearMap.mem_ker.mpr (hw_ker i))
        have hx₂_K1 : (⟨x₂, hx₂_K⟩ : K) ∈ K1 := by
          have : (⟨x₂, hx₂_K⟩ : K) = ∑ i : Fin s,
              c ⟨Fin.natAdd D.k i, ⟨0, by simp [len', Fin.append_right]⟩⟩ • (bK1 i).1 := by
            ext; simp [x₂, w]
          rw [this]
          exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (bK1 i).2
        have hx₁_eq : (⟨x₁, hx₁_K⟩ : K) = -(⟨x₂, hx₂_K⟩ : K) := by
          ext; exact eq_neg_of_add_eq_zero_left hrem
        have hx₂_KU : (⟨x₂, hx₂_K⟩ : K) ∈ KU := by
          have hneg : -(⟨x₂, hx₂_K⟩ : K) ∈ KU := hx₁_eq ▸ hx₁_KU
          exact (Submodule.neg_mem_iff KU).mp hneg
        have hx₂_in_inf : (⟨x₂, hx₂_K⟩ : K) ∈ KU ⊓ K1 := ⟨hx₂_KU, hx₂_K1⟩
        rw [hK1.inf_eq_bot, Submodule.mem_bot] at hx₂_in_inf
        have hx₂_zero : x₂ = 0 := congrArg Subtype.val hx₂_in_inf
        have hx₁_zero : x₁ = 0 := by
          have : x₁ + 0 = 0 := hx₂_zero ▸ hrem
          simpa using this
        have htop_c : ∀ j : Fin D.k,
            c ⟨Fin.castAdd s j, ⟨D.len j, by simp [len', Fin.append_left]⟩⟩ = 0 := by
          rw [Fintype.linearIndependent_iff] at hbotU_li
          exact hbotU_li _ hx₁_zero
        have hw_c : ∀ i : Fin s,
            c ⟨Fin.natAdd D.k i, ⟨0, by simp [len', Fin.append_right]⟩⟩ = 0 := by
          have hb_li := bK1.linearIndependent
          rw [Fintype.linearIndependent_iff] at hb_li
          refine hb_li _ (Subtype.ext (Subtype.ext ?_))
          simpa [x₂, w, Submodule.coe_sum] using hx₂_zero
        rintro ⟨j, t⟩
        revert t
        refine Fin.addCases (fun j₁ ↦ ?_) (fun i ↦ ?_) j
        · intro t
          by_cases hlt : t.1 < D.len j₁
          · exact hstep_c j₁ ⟨t.1, hlt⟩
          · have heq : t = ⟨D.len j₁, by simp [len', Fin.append_left]⟩ := by
              apply Fin.ext
              have ht2 := t.2
              simp only [len', Fin.append_left] at ht2
              dsimp only
              omega
            rw [heq]
            exact htop_c j₁
        · intro t
          have heq : t = ⟨0, by simp [len', Fin.append_right]⟩ := by
            apply Fin.ext
            have ht2 := t.2
            simp only [len', Fin.append_right] at ht2
            dsimp only
            omega
          rw [heq]
          exact hw_c i
      -- Cardinality check via rank-nullity
      have hcard : Fintype.card (Σ j : Fin k', Fin (len' j)) = Module.finrank E W := by
        have hKU_dim : Module.finrank E KU = D.k := by
          let eKU : KU ≃ₗ[E] (K ⊓ U : Submodule E W) :=
            { toFun := fun x ↦ ⟨x.1.1, x.2⟩
              invFun := fun y ↦ ⟨⟨y.1, y.2.1⟩, y.2⟩
              map_add' := fun _ _ ↦ rfl
              map_smul' := fun _ _ ↦ rfl
              left_inv := fun _ ↦ rfl
              right_inv := fun _ ↦ rfl }
          rw [eKU.finrank_eq, hKU_span, finrank_span_eq_card hbotU_li, Fintype.card_fin]
        have hK_dim : Module.finrank E K = D.k + s := by
          have hcomp := Submodule.finrank_add_eq_of_isCompl hK1
          omega
        have hU_dim : Module.finrank E U = ∑ j : Fin D.k, D.len j := by
          rw [Module.finrank_eq_card_basis D.basis, Fintype.card_sigma]
          simp
        have hrn : Module.finrank E U + Module.finrank E K = Module.finrank E W :=
          LinearMap.finrank_range_add_finrank_ker N
        rw [Fintype.card_sigma]
        simp only [Fintype.card_fin]
        rw [Fin.sum_univ_add]
        simp only [len', Fin.append_left, Fin.append_right, Finset.sum_add_distrib,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
        rw [← hU_dim]
        change Module.finrank E U + D.k + s = Module.finrank E W
        omega
      let b' := basisOfLinearIndependentOfCardEqFinrank' vecs hvecs_li hcard
      refine ⟨⟨k', len', hlen', head', hkill', b', fun j t ↦ ?_⟩⟩
      simp [b', vecs]

private lemma exists_jordanChainData {E W : Type*} [Field E] [AddCommGroup W] [Module E W]
    [FiniteDimensional E W] {N : Module.End E W} (hN : IsNilpotent N) :
    Nonempty (JordanChainData N) :=
  exists_jordanChainData_aux (Module.finrank E W) N hN le_rfl

/-! ### 3. Nilpotent Kernel Dimensions, Centralizer Dimension, and Conjugacy -/

private lemma JordanChainData.kerPowDim_eq {E W : Type*} [Field E] [AddCommGroup W] [Module E W]
    {N : Module.End E W} (D : JordanChainData N) (m : ℕ) :
    kerPowDim N m = ∑ j : Fin D.k, min (D.len j) m := by
  let S : Finset (Σ j : Fin D.k, Fin (D.len j)) :=
    univ.filter (fun p ↦ D.len p.1 ≤ p.2.1 + m)
  have hker_eq : LinearMap.ker (N ^ m) =
      Submodule.span E (D.basis '' (S : Set (Σ j : Fin D.k, Fin (D.len j)))) := by
    apply le_antisymm
    · intro x hx
      rw [LinearMap.mem_ker] at hx
      have hx_rep := (D.basis.sum_repr x).symm
      have hcoef : ∀ p : Σ j : Fin D.k, Fin (D.len j), p.2.1 + m < D.len p.1 →
          D.basis.repr x p = 0 := by
        intro p hp
        have h0 : ∑ q : Σ j : Fin D.k, Fin (D.len j),
            D.basis.repr x q • (N ^ m) (D.basis q) = 0 := by
          calc ∑ q, D.basis.repr x q • (N ^ m) (D.basis q)
              = ∑ q, (N ^ m) (D.basis.repr x q • D.basis q) :=
                Finset.sum_congr rfl fun _ _ ↦ (map_smul (N ^ m) _ _).symm
            _ = (N ^ m) (∑ q, D.basis.repr x q • D.basis q) := (map_sum ..).symm
            _ = (N ^ m) x := by rw [← hx_rep]
            _ = 0 := hx
        have hstep : ∀ q : Σ j : Fin D.k, Fin (D.len j),
            (N ^ m) (D.basis q) =
              if h : q.2.1 + m < D.len q.1 then D.basis ⟨q.1, ⟨q.2.1 + m, h⟩⟩ else 0 := by
          rintro ⟨j, t⟩
          rw [D.hbasis, ← mul_apply_eq_comp, ← pow_add, add_comm]
          split_ifs with hlt
          · rw [D.hbasis]
          · dsimp only at hlt
            have hle : D.len j ≤ t.1 + m := by omega
            obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hle
            rw [hr, add_comm, pow_add, mul_apply_eq_comp, D.hkill j, map_zero]
        let f : (Σ j : Fin D.k, Fin (D.len j)) → E := fun q ↦
          if h : m ≤ q.2.1 then
            D.basis.repr x ⟨q.1, ⟨q.2.1 - m, by omega⟩⟩
          else 0
        let g : (Σ j : Fin D.k, Fin (D.len j)) → W := fun q ↦
          if h : q.2.1 + m < D.len q.1 then
            D.basis.repr x q • D.basis ⟨q.1, ⟨q.2.1 + m, h⟩⟩
          else 0
        have hlin : ∑ q : Σ j : Fin D.k, Fin (D.len j), f q • D.basis q = 0 := by
          rw [← h0]
          have h1 :
              ∑ q : Σ j : Fin D.k, Fin (D.len j), D.basis.repr x q • (N ^ m) (D.basis q) =
              ∑ q ∈ univ.filter (fun q : Σ j : Fin D.k, Fin (D.len j) ↦ q.2.1 + m < D.len q.1),
                g q := by
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun q _ ↦ ?_
            rw [hstep q]
            simp only [g]
            split_ifs <;> simp
          rw [h1]
          have h2 :
              ∑ q : Σ j : Fin D.k, Fin (D.len j), f q • D.basis q =
              ∑ q ∈ univ.filter (fun q : Σ j : Fin D.k, Fin (D.len j) ↦ m ≤ q.2.1),
                f q • D.basis q := by
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun q _ ↦ ?_
            split_ifs with hq
            · rfl
            · simp [f, hq]
          rw [h2]
          refine Finset.sum_bij (fun q hq ↦ ⟨q.1, ⟨q.2.1 - m, by
              simp only [mem_filter, mem_univ, true_and] at hq; omega⟩⟩) ?_ ?_ ?_ ?_
          · intro q hq
            simp only [mem_filter, mem_univ, true_and] at hq ⊢
            have hq2 := q.2.2
            omega
          · intro q₁ hq₁ q₂ hq₂ heq
            simp only [mem_filter, mem_univ, true_and] at hq₁ hq₂
            cases q₁ with | mk j₁ t₁ =>
            cases q₂ with | mk j₂ t₂ =>
            dsimp only at hq₁ hq₂
            simp only [Sigma.mk.inj_iff] at heq
            rcases heq with ⟨rfl, ht'⟩
            congr 1
            have hval : t₁.1 - m = t₂.1 - m := by
              simpa using congrArg Fin.val (eq_of_heq ht')
            have ht₁ := t₁.2
            have ht₂ := t₂.2
            exact Fin.ext (by omega)
          · intro q hq
            simp only [mem_filter, mem_univ, true_and] at hq
            refine ⟨⟨q.1, ⟨q.2.1 + m, hq⟩⟩, by simp, ?_⟩
            ext <;> simp
          · intro q hq
            simp only [mem_filter, mem_univ, true_and] at hq
            have hq2 := q.2.2
            have hlt : q.2.1 - m + m < D.len q.1 := by omega
            simp only [f, g, hq, hlt, ↓reduceDIte]
            congr 2
            ext
            · rfl
            · simp [Nat.sub_add_cancel hq]
        have hli := D.basis.linearIndependent
        rw [Fintype.linearIndependent_iff] at hli
        have hq0 := hli f hlin ⟨p.1, ⟨p.2.1 + m, hp⟩⟩
        simpa [f] using hq0
      rw [hx_rep]
      refine Submodule.sum_mem _ fun p _ ↦ ?_
      by_cases hp : D.len p.1 ≤ p.2.1 + m
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨p, by simp [S, hp], rfl⟩)
      · rw [hcoef p (by omega), zero_smul]; exact Submodule.zero_mem _
    · rw [Submodule.span_le]
      rintro _ ⟨p, hp, rfl⟩
      simp only [Finset.mem_coe, S, mem_filter, mem_univ, true_and] at hp
      rw [SetLike.mem_coe, LinearMap.mem_ker, D.hbasis, ← mul_apply_eq_comp, ← pow_add,
        add_comm]
      obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hp
      rw [hr, add_comm, pow_add, mul_apply_eq_comp, D.hkill p.1, map_zero]
  rw [kerPowDim, hker_eq]
  have hli : LinearIndependent E (fun p : S ↦ D.basis p.1) :=
    D.basis.linearIndependent.comp Subtype.val Subtype.val_injective
  have himg : D.basis '' (S : Set (Σ j : Fin D.k, Fin (D.len j))) =
      Set.range (fun p : S ↦ D.basis p.1) := by
    ext y; simp
  rw [himg, finrank_span_eq_card hli, Fintype.card_coe]
  have hS : S.card = ∑ j : Fin D.k, (univ.filter (fun t : Fin (D.len j) ↦
      D.len j ≤ t.1 + m)).card := by
    rw [← Finset.card_sigma]
    refine Finset.card_bij (fun p _ ↦ p) ?_ ?_ ?_
    · intro p hp
      simp only [S, mem_filter, mem_univ, true_and, mem_sigma] at hp ⊢
      exact hp
    · intro _ _ _ _ h; exact h
    · intro p hp
      simp only [mem_sigma, mem_univ, mem_filter, true_and] at hp
      exact ⟨p, by simp [S, hp], rfl⟩
  rw [hS]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Fintype.card_fin (min (D.len j) m)]
  refine Finset.card_bij (fun t ht ↦ ⟨D.len j - 1 - t.1, by
      simp only [mem_filter, mem_univ, true_and] at ht; have := t.2; omega⟩) ?_ ?_ ?_
  · intro _ _; exact mem_univ _
  · intro t₁ _ t₂ _ heq
    have hval : D.len j - 1 - t₁.1 = D.len j - 1 - t₂.1 := congrArg Fin.val heq
    have ht₁ := t₁.2
    have ht₂ := t₂.2
    exact Fin.ext (by omega)
  · intro r _
    have hr := r.2
    refine ⟨⟨D.len j - 1 - r.1, by omega⟩, by simp; omega, Fin.ext (by dsimp only; omega)⟩

private lemma JordanChainData.jordanBlockCount_eq {E W : Type*} [Field E] [AddCommGroup W]
    [Module E W] {N : Module.End E W} (D : JordanChainData N) (m : ℕ) :
    jordanBlockCount N m = (univ.filter (fun j : Fin D.k ↦ m < D.len j)).card := by
  rw [jordanBlockCount, D.kerPowDim_eq (m + 1), D.kerPowDim_eq m]
  have hdiff :
      ∑ j : Fin D.k, min (D.len j) (m + 1) =
        (∑ j : Fin D.k, min (D.len j) m) +
          (univ.filter (fun j : Fin D.k ↦ m < D.len j)).card := by
    rw [Finset.card_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs <;> omega
  omega

private lemma JordanChainData.finrank_endCentralizer_eq {E W : Type*} [Field E]
    [AddCommGroup W] [Module E W] [FiniteDimensional E W]
    {N : Module.End E W} (D : JordanChainData N) :
    Module.finrank E (endCentralizer N) =
      ∑ m ∈ Finset.range (Module.finrank E W), (jordanBlockCount N m) ^ 2 := by
  let Φ : endCentralizer N ≃ₗ[E] ∀ j : Fin D.k, LinearMap.ker (N ^ D.len j) :=
    { toFun := fun X j ↦ ⟨X.1 (D.head j), by
        rw [LinearMap.mem_ker]
        have hcomm : ∀ r : ℕ, X.1 * N ^ r = N ^ r * X.1 := by
          intro r
          induction r with
          | zero => simp
          | succ r ih =>
            calc X.1 * N ^ (r + 1) = (X.1 * N ^ r) * N := by rw [pow_succ, mul_assoc]
              _ = (N ^ r * X.1) * N := by rw [ih]
              _ = N ^ r * (X.1 * N) := by rw [mul_assoc]
              _ = N ^ r * (N * X.1) := by rw [X.2]
              _ = N ^ (r + 1) * X.1 := by rw [pow_succ, mul_assoc]
        have h1 := congrArg (fun f ↦ f (D.head j)) (hcomm (D.len j))
        simpa [mul_apply_eq_comp, D.hkill j] using h1.symm⟩
      invFun := fun y ↦
        ⟨D.basis.constr E (fun p ↦ (N ^ p.2.1) (y p.1).1), by
          rw [mem_endCentralizer_iff]
          apply D.basis.ext
          rintro ⟨j, t⟩
          simp only [mul_apply_eq_comp, D.basis.constr_basis]
          have hstep : N (D.basis ⟨j, t⟩) = (N ^ (t.1 + 1)) (D.head j) := by
            rw [D.hbasis, ← mul_apply_eq_comp, ← pow_succ']
          rw [hstep]
          by_cases hlt : t.1 + 1 < D.len j
          · have hbv : (N ^ (t.1 + 1)) (D.head j) = D.basis ⟨j, ⟨t.1 + 1, hlt⟩⟩ :=
              (D.hbasis j ⟨t.1 + 1, hlt⟩).symm
            rw [hbv, D.basis.constr_basis, pow_succ', mul_apply_eq_comp]
          · have ht2 := t.2
            have heq : t.1 + 1 = D.len j := by omega
            rw [heq, D.hkill j, map_zero, ← mul_apply_eq_comp, ← pow_succ', heq,
              LinearMap.mem_ker.mp (y j).2]⟩
      map_add' := fun _ _ ↦ by ext j; rfl
      map_smul' := fun _ _ ↦ by ext j; rfl
      left_inv := fun X ↦ by
        apply Subtype.ext
        apply D.basis.ext
        rintro ⟨j, t⟩
        change (D.basis.constr E (fun p ↦ (N ^ p.2.1) (X.1 (D.head p.1)))) (D.basis ⟨j, t⟩) =
          X.1 (D.basis ⟨j, t⟩)
        rw [D.basis.constr_basis, D.hbasis]
        have hcomm : ∀ r : ℕ, X.1 * N ^ r = N ^ r * X.1 := by
          intro r
          induction r with
          | zero => simp
          | succ r ih =>
            calc X.1 * N ^ (r + 1) = (X.1 * N ^ r) * N := by rw [pow_succ, mul_assoc]
              _ = (N ^ r * X.1) * N := by rw [ih]
              _ = N ^ r * (X.1 * N) := by rw [mul_assoc]
              _ = N ^ r * (N * X.1) := by rw [X.2]
              _ = N ^ (r + 1) * X.1 := by rw [pow_succ, mul_assoc]
        have h1 := congrArg (fun f ↦ f (D.head j)) (hcomm t.1)
        simpa [mul_apply_eq_comp] using h1.symm
      right_inv := fun y ↦ by
        ext j
        have h0 : D.head j = D.basis ⟨j, ⟨0, D.hlen j⟩⟩ := by
          rw [D.hbasis]; simp
        change (D.basis.constr E (fun p ↦ (N ^ p.2.1) (y p.1).1)) (D.head j) = (y j).1
        rw [h0, D.basis.constr_basis]
        simp }
  rw [Φ.finrank_eq, Module.finrank_pi_fintype]
  have hlen_le : ∀ j : Fin D.k, D.len j ≤ Module.finrank E W := by
    intro j
    rw [Module.finrank_eq_card_basis D.basis, Fintype.card_sigma]
    simp only [Fintype.card_fin]
    exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (mem_univ j)
  calc
    ∑ j : Fin D.k, Module.finrank E (LinearMap.ker (N ^ D.len j))
      = ∑ j : Fin D.k, ∑ i : Fin D.k, min (D.len i) (D.len j) :=
        Finset.sum_congr rfl fun j _ ↦ D.kerPowDim_eq (D.len j)
    _ = ∑ j : Fin D.k, ∑ i : Fin D.k,
          ∑ m ∈ Finset.range (Module.finrank E W),
            (if m < D.len i then 1 else 0) * (if m < D.len j then 1 else 0) := by
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
        have hmin : min (D.len i) (D.len j) ≤ Module.finrank E W :=
          le_trans (min_le_left _ _) (hlen_le i)
        have hcard :
            (∑ m ∈ Finset.range (Module.finrank E W),
              (if m < D.len i then 1 else 0) * (if m < D.len j then 1 else 0)) =
            ((Finset.range (Module.finrank E W)).filter
              (fun m ↦ m < min (D.len i) (D.len j))).card := by
          rw [Finset.card_filter]
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          by_cases hi : m < D.len i <;> by_cases hj : m < D.len j <;> simp [hi, hj]
        rw [hcard]
        have hfilt : (Finset.range (Module.finrank E W)).filter
            (fun m ↦ m < min (D.len i) (D.len j)) =
            Finset.range (min (D.len i) (D.len j)) := by
          ext m; simp only [mem_filter, mem_range]; omega
        rw [hfilt, Finset.card_range]
    _ = ∑ m ∈ Finset.range (Module.finrank E W), (jordanBlockCount N m) ^ 2 := by
        rw [Finset.sum_comm]
        trans ∑ i : Fin D.k, ∑ m ∈ Finset.range (Module.finrank E W),
            ∑ j : Fin D.k, (if m < D.len i then 1 else 0) * (if m < D.len j then 1 else 0)
        · exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [D.jordanBlockCount_eq m, sq, Finset.card_filter, Finset.sum_mul_sum]

/-- For a nilpotent endomorphism `N` on a finite-dimensional space `W`, all Jordan block counts
above `dim W` vanish. -/
theorem jordanBlockCount_eq_zero_of_isNilpotent {E W : Type*} [Field E] [AddCommGroup W]
    [Module E W] [FiniteDimensional E W] {N : Module.End E W} (hN : IsNilpotent N)
    {m : ℕ} (hm : Module.finrank E W ≤ m) :
    jordanBlockCount N m = 0 := by
  obtain ⟨D⟩ := exists_jordanChainData hN
  rw [D.jordanBlockCount_eq m, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro j _
  have hle : D.len j ≤ Module.finrank E W := by
    rw [Module.finrank_eq_card_basis D.basis, Fintype.card_sigma]
    simp only [Fintype.card_fin]
    exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (mem_univ j)
  omega

/-- Exact nilpotent centralizer dimension formula:
$\dim_E Z(N) = \sum_{m < \dim_E W} b_m(N)^2$. -/
theorem finrank_endCentralizer_eq_sum_of_isNilpotent {E W : Type*} [Field E] [AddCommGroup W]
    [Module E W] [FiniteDimensional E W] {N : Module.End E W} (hN : IsNilpotent N) :
    Module.finrank E (endCentralizer N) =
      ∑ m ∈ Finset.range (Module.finrank E W), (jordanBlockCount N m) ^ 2 := by
  obtain ⟨D⟩ := exists_jordanChainData hN
  exact D.finrank_endCentralizer_eq

/-- For a nilpotent endomorphism `N` on `W` and any `M ≥ dim W`, the Jordan block counts sum to
`dim W`. -/
theorem sum_jordanBlockCount_of_isNilpotent {E W : Type*} [Field E] [AddCommGroup W]
    [Module E W] [FiniteDimensional E W] {N : Module.End E W} (hN : IsNilpotent N)
    {M : ℕ} (hM : Module.finrank E W ≤ M) :
    ∑ m ∈ Finset.range M, jordanBlockCount N m = Module.finrank E W := by
  obtain ⟨D⟩ := exists_jordanChainData hN
  have hlen_le : ∀ j : Fin D.k, D.len j ≤ M := fun j ↦ by
    have hj : D.len j ≤ Module.finrank E W := by
      rw [Module.finrank_eq_card_basis D.basis, Fintype.card_sigma]
      simp only [Fintype.card_fin]
      exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (mem_univ j)
    exact hj.trans hM
  calc
    ∑ m ∈ Finset.range M, jordanBlockCount N m
      = ∑ m ∈ Finset.range M, ∑ j : Fin D.k, if m < D.len j then 1 else 0 := by
          refine Finset.sum_congr rfl fun m _ ↦ by rw [D.jordanBlockCount_eq m, Finset.card_filter]
    _ = ∑ j : Fin D.k, ∑ m ∈ Finset.range M, if m < D.len j then 1 else 0 := Finset.sum_comm
    _ = ∑ j : Fin D.k, D.len j := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [← Finset.card_filter]
          have hfilt : (Finset.range M).filter (fun m ↦ m < D.len j) = Finset.range (D.len j) := by
            ext m; simp only [mem_filter, mem_range]; have := hlen_le j; omega
          rw [hfilt, Finset.card_range]
    _ = Module.finrank E W := by
          rw [Module.finrank_eq_card_basis D.basis, Fintype.card_sigma]; simp

/-- For a nilpotent endomorphism `N`, `b_m(N) ≤ b_0(N)` for every `m`. -/
theorem jordanBlockCount_le_zero_of_isNilpotent {E W : Type*} [Field E] [AddCommGroup W]
    [Module E W] [FiniteDimensional E W] {N : Module.End E W} (hN : IsNilpotent N) (m : ℕ) :
    jordanBlockCount N m ≤ jordanBlockCount N 0 := by
  obtain ⟨D⟩ := exists_jordanChainData hN
  rw [D.jordanBlockCount_eq m, D.jordanBlockCount_eq 0]
  refine Finset.card_le_card fun j hj ↦ ?_
  simp only [mem_filter, mem_univ, true_and] at hj ⊢
  omega

private lemma card_filter_len_split {E W : Type*} [Field E] [AddCommGroup W] [Module E W]
    {N : Module.End E W} (D : JordanChainData N) (a : ℕ) :
    (univ.filter (fun j : Fin D.k ↦ a < D.len j)).card =
      (univ.filter (fun j : Fin D.k ↦ D.len j = a + 1)).card +
      (univ.filter (fun j : Fin D.k ↦ a + 1 < D.len j)).card := by
  rw [← Finset.card_union_of_disjoint]
  · congr 1; ext j; simp only [mem_filter, mem_univ, true_and, mem_union]; omega
  · rw [Finset.disjoint_left]
    intro j h1 h2
    simp only [mem_filter, mem_univ, true_and] at h1 h2; omega

theorem endConjugate_of_nilpotent_of_kerPowDim_eq {E W₁ W₂ : Type*} [Field E]
    [AddCommGroup W₁] [Module E W₁] [FiniteDimensional E W₁]
    [AddCommGroup W₂] [Module E W₂] [FiniteDimensional E W₂]
    {N₁ : Module.End E W₁} {N₂ : Module.End E W₂}
    (hN₁ : IsNilpotent N₁) (hN₂ : IsNilpotent N₂)
    (hdim : ∀ m : ℕ, kerPowDim N₁ m = kerPowDim N₂ m) :
    EndConjugate N₁ N₂ := by
  obtain ⟨D₁⟩ := exists_jordanChainData hN₁
  obtain ⟨D₂⟩ := exists_jordanChainData hN₂
  have hb : ∀ m : ℕ, jordanBlockCount N₁ m = jordanBlockCount N₂ m := fun m ↦ by
    simp only [jordanBlockCount, hdim]
  have hmult : ∀ a : ℕ,
      (univ.filter (fun j : Fin D₁.k ↦ D₁.len j = a)).card =
      (univ.filter (fun j : Fin D₂.k ↦ D₂.len j = a)).card := by
    intro a
    cases a with
    | zero =>
      have h1 : univ.filter (fun j : Fin D₁.k ↦ D₁.len j = 0) = ∅ := by
        ext j; simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false]
        have := D₁.hlen j; omega
      have h2 : univ.filter (fun j : Fin D₂.k ↦ D₂.len j = 0) = ∅ := by
        ext j; simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false]
        have := D₂.hlen j; omega
      rw [h1, h2]
      rfl
    | succ a =>
      have h1 := card_filter_len_split D₁ a
      have h2 := card_filter_len_split D₂ a
      have hba := hb a
      have hba1 := hb (a + 1)
      rw [D₁.jordanBlockCount_eq, D₂.jordanBlockCount_eq] at hba hba1
      omega
  -- Construct length-preserving bijection `σ : Fin D₁.k ≃ Fin D₂.k`
  have hfiber : ∀ a : ℕ,
      Nonempty ({j : Fin D₁.k // D₁.len j = a} ≃ {j : Fin D₂.k // D₂.len j = a}) := by
    intro a
    apply Fintype.card_eq.mp
    simpa [Fintype.card_subtype] using hmult a
  let σf : ∀ a : ℕ, {j : Fin D₁.k // D₁.len j = a} ≃ {j : Fin D₂.k // D₂.len j = a} :=
    fun a ↦ Classical.choice (hfiber a)
  let σ : Fin D₁.k ≃ Fin D₂.k :=
    { toFun := fun j ↦ (σf (D₁.len j) ⟨j, rfl⟩).1
      invFun := fun j ↦ ((σf (D₂.len j)).symm ⟨j, rfl⟩).1
      left_inv := fun j ↦ by
        have hlen : D₂.len (σf (D₁.len j) ⟨j, rfl⟩).1 = D₁.len j :=
          (σf (D₁.len j) ⟨j, rfl⟩).2
        have : ∀ (a b : ℕ) (h : a = b) (x : {j : Fin D₁.k // D₁.len j = b}),
            ((σf a).symm ⟨(σf b x).1, h.symm ▸ (σf b x).2⟩).1 = x.1 := by
          rintro a _ rfl x; simp
        exact this _ _ hlen ⟨j, rfl⟩
      right_inv := fun j ↦ by
        have hlen : D₁.len ((σf (D₂.len j)).symm ⟨j, rfl⟩).1 = D₂.len j :=
          ((σf (D₂.len j)).symm ⟨j, rfl⟩).2
        have : ∀ (a b : ℕ) (h : a = b) (x : {j : Fin D₂.k // D₂.len j = b}),
            (σf a ⟨((σf b).symm x).1, h.symm ▸ ((σf b).symm x).2⟩).1 = x.1 := by
          rintro a _ rfl x; simp
        exact this _ _ hlen ⟨j, rfl⟩ }
  have hσ_len : ∀ j : Fin D₁.k, D₂.len (σ j) = D₁.len j := fun j ↦
    (σf (D₁.len j) ⟨j, rfl⟩).2
  let idxEquiv : (Σ j : Fin D₁.k, Fin (D₁.len j)) ≃ (Σ j : Fin D₂.k, Fin (D₂.len j)) :=
    { toFun := fun p ↦ ⟨σ p.1, ⟨p.2.1, (hσ_len p.1).symm ▸ p.2.2⟩⟩
      invFun := fun q ↦ ⟨σ.symm q.1, ⟨q.2.1, by
        have := hσ_len (σ.symm q.1); rw [σ.apply_symm_apply] at this; omega⟩⟩
      left_inv := fun ⟨j, t⟩ ↦ Sigma.ext (σ.symm_apply_apply j)
        ((Fin.heq_ext_iff (by simp)).mpr rfl)
      right_inv := fun ⟨j, t⟩ ↦ Sigma.ext (σ.apply_symm_apply j)
        ((Fin.heq_ext_iff (by simp)).mpr rfl) }
  let e : W₁ ≃ₗ[E] W₂ := D₁.basis.equiv D₂.basis idxEquiv
  refine ⟨e, ?_⟩
  apply D₁.basis.ext
  rintro ⟨j, t⟩
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
  rw [D₁.hbasis, ← mul_apply_eq_comp, ← pow_succ']
  have he_b : e (D₁.basis ⟨j, t⟩) = D₂.basis (idxEquiv ⟨j, t⟩) := D₁.basis.equiv_apply _ _ _
  rw [D₁.hbasis] at he_b
  by_cases hlt : t.1 + 1 < D₁.len j
  · have h1 : (N₁ ^ (t.1 + 1)) (D₁.head j) = D₁.basis ⟨j, ⟨t.1 + 1, hlt⟩⟩ :=
      (D₁.hbasis j ⟨t.1 + 1, hlt⟩).symm
    rw [h1, D₁.basis.equiv_apply, D₂.hbasis]
    have h2 : e ((N₁ ^ t.1) (D₁.head j)) = (N₂ ^ t.1) (D₂.head (σ j)) := by
      rw [he_b, D₂.hbasis]; rfl
    rw [h2, ← mul_apply_eq_comp, ← pow_succ']
    rfl
  · have ht2 := t.2
    have heq : t.1 + 1 = D₁.len j := by omega
    rw [heq, D₁.hkill j, map_zero]
    have h2 : e ((N₁ ^ t.1) (D₁.head j)) = (N₂ ^ t.1) (D₂.head (σ j)) := by
      rw [he_b, D₂.hbasis]; rfl
    rw [h2, ← mul_apply_eq_comp, ← pow_succ', heq, ← hσ_len j, D₂.hkill (σ j)]

end PaperLib.AlgebraicGeometry.PerverseSheaves
