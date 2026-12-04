/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.GroupTheory.PGroup
public import PaperLib.NumberTheory.Iwasawa.SouleChernTower.BrauerCharHom
public import TauCeti.RepresentationTheory.CharacterTable.VirtualCharacter

import Mathlib.FieldTheory.Separable
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.RepresentationTheory.Maschke
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.GroupTheory.Nilpotent
import TauCeti.LinearAlgebra.Charpoly.Quotient
import TauCeti.RepresentationTheory.Charpoly
import TauCeti.RepresentationTheory.Induction.VirtualCharacter
import TauCeti.RepresentationTheory.PGroupInvariants

/-!
# Modular Nilpotent Monomiality and Brauer Characters of Coprime Nilpotent Groups

Establishes the characteristic-`p` representation-theoretic core of the Green–Brauer virtual
character lift:

1. Normal `p`-subgroup invariance of characteristic polynomials in characteristic `p`
   (`charpoly_mul_eq_of_normal_isPGroup`).
2. Explicit monomial representations `monomialRep L K χ` and exact computation of their
   Brauer characters via cycle-orbit characteristic polynomials `X^d - α`
   (`repBrauerChar_monomialRep`).
3. Monomiality of every irreducible representation of a finite nilpotent group `H` with
   `(Nat.card H : L) ≠ 0` over an algebraically closed field `L`
   (`exists_monomialRep_equiv_of_isIrreducible_of_isNilpotent`).
4. Consequence: `repBrauerChar Fq ρ ∈ virtualCharacters ℂ H` for every finite-dimensional
   representation of a finite nilpotent `p'`-group `H` over `AlgebraicClosure Fq`.
-/

public noncomputable section

open Matrix Module Polynomial TauCeti
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.BrauerCharHom
open scoped BigOperators commutatorElement DirectSum

namespace PaperLib.NumberTheory.Iwasawa.SouleChernTower.ModularMonomialRep

private lemma charP_algebraicClosure (Fq : Type*) [Field Fq] :
    CharP (AlgebraicClosure Fq) (ringChar Fq) :=
  charP_of_injective_algebraMap (algebraMap Fq (AlgebraicClosure Fq)).injective (ringChar Fq)

/-- Brauer character attached to an arbitrary finite-dimensional representation over
`AlgebraicClosure Fq`. -/
def repBrauerChar (Fq : Type*) [Field Fq] [Finite Fq] {G V : Type*} [Group G]
    [AddCommGroup V] [Module (AlgebraicClosure Fq) V] [FiniteDimensional (AlgebraicClosure Fq) V]
    (ρ : Representation (AlgebraicClosure Fq) G V) (g : G) : ℂ :=
  ((ρ g).charpoly.roots.map (brauerLiftVal Fq)).sum

theorem repBrauerChar_eq_sum_roots (Fq : Type*) [Field Fq] [Finite Fq] {G V : Type*} [Group G]
    [AddCommGroup V] [Module (AlgebraicClosure Fq) V] [FiniteDimensional (AlgebraicClosure Fq) V]
    (ρ : Representation (AlgebraicClosure Fq) G V) (g : G) :
    repBrauerChar Fq ρ g = ((ρ g).charpoly.roots.map (brauerLiftVal Fq)).sum := by
  unfold repBrauerChar; rfl

theorem repBrauerChar_of_equiv (Fq : Type*) [Field Fq] [Finite Fq] {G V W : Type*}
    [Group G] [AddCommGroup V] [Module (AlgebraicClosure Fq) V]
    [FiniteDimensional (AlgebraicClosure Fq) V] [AddCommGroup W] [Module (AlgebraicClosure Fq) W]
    [FiniteDimensional (AlgebraicClosure Fq) W]
    {ρ : Representation (AlgebraicClosure Fq) G V} {σ : Representation (AlgebraicClosure Fq) G W}
    (e : ρ.Equiv σ) (g : G) :
    repBrauerChar Fq ρ g = repBrauerChar Fq σ g := by
  unfold repBrauerChar
  rw [e.charpoly_apply_eq g]

theorem charpoly_mul_eq_of_normal_isPGroup {k G V : Type*} [Field k] [Group G] [Finite G]
    [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    {p : ℕ} [Fact p.Prime] [CharP k p]
    (ρ : Representation k G V) (N : Subgroup G) [N.Normal] (hN : IsPGroup p N)
    (g : G) (u : N) :
    (ρ (g * u)).charpoly = (ρ g).charpoly := by
  obtain ⟨d, hd⟩ : ∃ d, finrank k V = d := ⟨_, rfl⟩
  induction d using Nat.strong_induction_on generalizing V with
  | _ d ih =>
    by_cases hd0 : d = 0
    · subst hd0
      have _ : Subsingleton V := Module.finrank_zero_iff.mp hd
      have heq : ρ (g * u) = ρ g := LinearMap.ext fun _ ↦ Subsingleton.elim _ _
      rw [heq]
    have _ : Nontrivial V := Module.nontrivial_of_finrank_pos (by omega : 0 < finrank k V)
    let W : Submodule k V := Representation.invariants (ρ.comp N.subtype)
    have hWne : W ≠ ⊥ := by
      refine Representation.invariants_ne_bot_of_forall_pow_eq_one p (ρ.comp N.subtype) fun x ↦ ?_
      obtain ⟨n, hn⟩ := hN x
      exact ⟨n, by rw [← map_pow, hn, map_one]⟩
    have hW_stab : ∀ h : G, W ≤ W.comap (ρ h) := fun h v hv x ↦ by
      have hconj : h⁻¹ * (x : G) * h ∈ N := by
        have := Subgroup.Normal.conj_mem' (inferInstance : N.Normal) (x : G) x.2 h
        simpa [mul_assoc] using this
      have hx : ρ (h⁻¹ * (x : G) * h) v = v := hv ⟨h⁻¹ * x * h, hconj⟩
      change ρ (x : G) (ρ h v) = ρ h v
      calc ρ (x : G) (ρ h v) = ρ ((x : G) * h) v := by rw [map_mul, mul_apply_eq_comp]
        _ = ρ (h * (h⁻¹ * (x : G) * h)) v := by congr 1; group
        _ = ρ h (ρ (h⁻¹ * (x : G) * h) v) := by rw [map_mul, mul_apply_eq_comp]
        _ = ρ h v := by rw [hx]
    have hW_pos : 0 < finrank k W :=
      Nat.pos_of_ne_zero fun h0 ↦ hWne (Submodule.finrank_eq_zero.mp h0)
    have hQ_lt : finrank k (V ⧸ W) < d := by
      have h := Submodule.finrank_quotient_add_finrank W
      omega
    let ρQ : Representation k G (V ⧸ W) :=
      { toFun := fun h ↦ W.mapQ W (ρ h) (hW_stab h)
        map_one' := by
          ext v; simp [Submodule.mapQ_apply]
        map_mul' := fun a b ↦ by
          ext v; simp [Submodule.mapQ_apply, map_mul] }
    rw [LinearMap.charpoly_eq_charpoly_restrict_mul_charpoly_mapQ W (ρ (g * u)) (hW_stab (g * u)),
      LinearMap.charpoly_eq_charpoly_restrict_mul_charpoly_mapQ W (ρ g) (hW_stab g)]
    congr 1
    · congr 1
      ext ⟨v, hv⟩
      simp only [LinearMap.restrict_apply, map_mul, mul_apply_eq_comp]
      have hvu : ρ (u : G) v = v := hv u
      rw [hvu]
    · exact ih (finrank k (V ⧸ W)) hQ_lt ρQ rfl

/-- Explicit monomial representation on `H ⧸ K → k` induced by `χ : K →* kˣ`. -/
def monomialRep (k : Type*) [Field k] {H : Type*} [Group H]
    (K : Subgroup H) (χ : K →* kˣ) : Representation k H (H ⧸ K → k) where
  toFun h :=
    { toFun := fun f q ↦
        (χ ⟨(Quotient.out q)⁻¹ * h * Quotient.out (h⁻¹ • q), by
          rw [mul_assoc, ← QuotientGroup.eq]
          have h1 : ((h * Quotient.out (h⁻¹ • q) : H) : H ⧸ K) = q := by
            rw [← smul_eq_mul, MulAction.Quotient.mk_smul_out, smul_inv_smul]
          exact (QuotientGroup.out_eq' q).trans h1.symm⟩ : k) * f (h⁻¹ • q)
      map_add' := fun f₁ f₂ ↦ funext fun q ↦ by simp [mul_add]
      map_smul' := fun c f ↦ funext fun q ↦ by simp [smul_eq_mul]; ring }
  map_one' := by
    ext f q
    change (χ ⟨(Quotient.out q)⁻¹ * 1 * Quotient.out ((1 : H)⁻¹ • q), _⟩ : k) *
      f ((1 : H)⁻¹ • q) = f q
    have h1 : (⟨(Quotient.out q)⁻¹ * 1 * Quotient.out ((1 : H)⁻¹ • q), by
        rw [mul_assoc, ← QuotientGroup.eq]; simp⟩ : K) = 1 :=
      Subtype.ext (by simp)
    rw [h1, map_one, Units.val_one, one_mul, inv_one, one_smul]
  map_mul' h₁ h₂ := by
    ext f q
    change (χ ⟨(Quotient.out q)⁻¹ * (h₁ * h₂) * Quotient.out ((h₁ * h₂)⁻¹ • q), _⟩ : k) *
        f ((h₁ * h₂)⁻¹ • q) =
      (χ ⟨(Quotient.out q)⁻¹ * h₁ * Quotient.out (h₁⁻¹ • q), _⟩ : k) *
        ((χ ⟨(Quotient.out (h₁⁻¹ • q))⁻¹ * h₂ * Quotient.out (h₂⁻¹ • (h₁⁻¹ • q)), _⟩ : k) *
          f (h₂⁻¹ • (h₁⁻¹ • q)))
    have hq' : (h₁ * h₂)⁻¹ • q = h₂⁻¹ • (h₁⁻¹ • q) := by rw [_root_.mul_inv_rev, mul_smul]
    conv_rhs => rw [← mul_assoc]
    rw [← Units.val_mul, ← map_mul]
    refine congrArg₂ (· * ·)
      (congrArg (fun x : K ↦ (χ x : k)) (Subtype.ext ?_)) (congrArg f hq')
    simp only [Subgroup.coe_mul, hq']
    group

private lemma monomialRep_apply (k : Type*) [Field k] {H : Type*} [Group H]
    (K : Subgroup H) (χ : K →* kˣ) (h : H) (f : H ⧸ K → k) (q : H ⧸ K) :
    monomialRep k K χ h f q =
      (χ ⟨(Quotient.out q)⁻¹ * h * Quotient.out (h⁻¹ • q), by
        rw [mul_assoc, ← QuotientGroup.eq]
        have h1 : ((h * Quotient.out (h⁻¹ • q) : H) : H ⧸ K) = q := by
          rw [← smul_eq_mul, MulAction.Quotient.mk_smul_out, smul_inv_smul]
        exact (QuotientGroup.out_eq' q).trans h1.symm⟩ : k) * f (h⁻¹ • q) := rfl

private lemma charpoly_weighted_cycle {k : Type*} [Field k] {d : ℕ} (hd : 0 < d) (α : k)
    (T : Module.End k (Fin d → k))
    (hstep : ∀ i : Fin d, (hi : i.1 + 1 < d) → T (Pi.single i 1) = Pi.single ⟨i.1 + 1, hi⟩ 1)
    (hwrap : T (Pi.single ⟨d - 1, by omega⟩ 1) = α • Pi.single ⟨0, hd⟩ 1) :
    T.charpoly = X ^ d - C α := by
  let b := Pi.basisFun k (Fin d)
  rw [← LinearMap.charpoly_toMatrix T b]
  set M := LinearMap.toMatrix b b T
  have hM : ∀ i j : Fin d, M i j =
      if h : j.1 + 1 < d then if i.1 = j.1 + 1 then 1 else 0
      else if i.1 = 0 then α else 0 := by
    intro i j
    change LinearMap.toMatrix b b T i j = _
    rw [LinearMap.toMatrix_apply, Pi.basisFun_apply, Pi.basisFun_repr]
    by_cases hj : j.1 + 1 < d
    · rw [dite_eq_left hj, hstep j hj, Pi.single_apply]
      by_cases hij : i = ⟨j.1 + 1, hj⟩
      · subst hij; simp
      · have hne : i.1 ≠ j.1 + 1 := fun h ↦ hij (Fin.ext h)
        simp [hij, hne]
    · rw [dite_eq_right hj]
      have hjlast : j = ⟨d - 1, by omega⟩ := Fin.ext (by change j.1 = d - 1; have := j.2; omega)
      rw [hjlast, hwrap, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
      by_cases hi0 : i = ⟨0, hd⟩
      · subst hi0; simp
      · have hne : i.1 ≠ 0 := fun h ↦ hi0 (Fin.ext h)
        simp [hi0, hne]
  rw [Matrix.charpoly, Matrix.charmatrix, Matrix.det_apply]
  have hmapM : RingHom.mapMatrix (C : k →+* Polynomial k) M = M.map C := rfl
  rw [hmapM]
  let c : Equiv.Perm (Fin d) :=
    { toFun := fun j ↦ if h : j.1 + 1 < d then ⟨j.1 + 1, h⟩ else ⟨0, hd⟩
      invFun := fun j ↦ if h : 0 < j.1 then ⟨j.1 - 1, by omega⟩ else ⟨d - 1, by omega⟩
      left_inv := fun j ↦ by
        dsimp only
        by_cases h1 : j.1 + 1 < d
        · rw [dite_eq_left h1]; apply Fin.ext; simp
        · rw [dite_eq_right h1]; apply Fin.ext; have := j.2; simp; omega
      right_inv := fun j ↦ by
        dsimp only
        by_cases h1 : 0 < j.1
        · rw [dite_eq_left h1]
          have hlt : j.1 - 1 + 1 < d := by have := j.2; omega
          rw [dite_eq_left hlt]; apply Fin.ext; change j.1 - 1 + 1 = j.1; omega
        · rw [dite_eq_right h1]
          have hnot : ¬ (d - 1) + 1 < d := by omega
          rw [dite_eq_right hnot]; apply Fin.ext; change 0 = j.1; omega }
  have hterm (σ : Equiv.Perm (Fin d)) (h1 : σ ≠ 1) (hc : σ ≠ c) :
      ∏ i : Fin d, (Matrix.scalar (Fin d) (X : Polynomial k) - M.map C) (σ i) i = 0 := by
    have hnz : ∀ j : Fin d, σ j ≠ j → σ j ≠ c j →
        (Matrix.scalar (Fin d) (X : Polynomial k) - M.map C) (σ j) j = 0 := fun j hne1 hnec ↦ by
      simp only [Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.map_apply,
        hne1, ↓reduceIte, zero_sub, neg_eq_zero, map_eq_zero, hM]
      by_cases hj : j.1 + 1 < d
      · rw [dite_eq_left hj]
        have hne : (σ j).1 ≠ j.1 + 1 := fun h ↦ hnec (Fin.ext (by simp [c, hj, h]))
        simp [hne]
      · rw [dite_eq_right hj]
        have hne : (σ j).1 ≠ 0 := fun h ↦ hnec (Fin.ext (by simp [c, hj, h]))
        simp [hne]
    by_contra hprod0
    have hall : ∀ j : Fin d, σ j = j ∨ σ j = c j := fun j ↦ by
      by_contra hnot; push Not at hnot
      exact hprod0 (Finset.prod_eq_zero (Finset.mem_univ j) (hnz j hnot.1 hnot.2))
    -- If `d = 1`, `Perm (Fin 1)` is a subsingleton so `σ = 1`.
    by_cases hd1 : d = 1
    · subst hd1
      exact h1 (Equiv.ext fun j ↦ Subsingleton.elim _ _)
    -- For `d ≥ 2`, `c j ≠ j` for all `j`. If `σ j = c j` for some `j`, then `σ` can't fix `c j`
    -- (injectivity of `σ`), so `σ (c j) = c (c j)`, and by iteration `σ = c` everywhere!
    have hex_move : ∃ j : Fin d, σ j = c j := by
      by_contra hnone; push Not at hnone
      exact h1 (Equiv.ext fun j ↦ (hall j).resolve_right (hnone j))
    obtain ⟨j₀, hj₀⟩ := hex_move
    have hstep_c : ∀ j : Fin d, σ j = c j → σ (c j) = c (c j) := fun j hj ↦ by
      rcases hall (c j) with hfix | hcyc
      · exfalso
        have hEq : c j = j := σ.injective (hfix.trans hj.symm)
        have hne : c j ≠ j := by
          intro heq
          have hv := congrArg Fin.val heq
          dsimp [c] at hv
          by_cases hlt : j.1 + 1 < d
          · rw [dite_eq_left hlt] at hv; change j.1 + 1 = j.1 at hv; omega
          · rw [dite_eq_right hlt] at hv; change 0 = j.1 at hv; have := j.2; omega
        exact hne hEq
      · exact hcyc
    have hiter : ∀ k : ℕ, σ (c^[k] j₀) = c (c^[k] j₀) := fun k ↦ by
      induction k with
      | zero => simpa using hj₀
      | succ k ih => rw [Function.iterate_succ_apply']; exact hstep_c _ ih
    have hval_c (k : ℕ) : (c^[k] j₀).1 = (j₀.1 + k) % d := by
      induction k with
      | zero => simp [Nat.mod_eq_of_lt j₀.2]
      | succ k ih =>
        rw [Function.iterate_succ_apply']
        change (if h : (c^[k] j₀).1 + 1 < d then (⟨(c^[k] j₀).1 + 1, h⟩ : Fin d) else ⟨0, hd⟩).1 = _
        split_ifs with hlt
        · dsimp only
          rw [ih] at hlt ⊢
          have h1 : (j₀.1 + k) % d + 1 = ((j₀.1 + k) % d + 1) % d := (Nat.mod_eq_of_lt hlt).symm
          rw [h1, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
        · dsimp only
          rw [ih] at hlt
          have hmod : (j₀.1 + k) % d = d - 1 := by
            have := Nat.mod_lt (j₀.1 + k) hd; omega
          have hdiv : d ∣ j₀.1 + (k + 1) := by
            have hEq : j₀.1 + k = d * ((j₀.1 + k) / d) + (j₀.1 + k) % d :=
              (Nat.div_add_mod _ _).symm
            rw [hmod] at hEq
            refine ⟨(j₀.1 + k) / d + 1, ?_⟩
            rw [mul_add, mul_one]; omega
          exact (Nat.mod_eq_zero_of_dvd hdiv).symm
    refine hc (Equiv.ext fun j ↦ ?_)
    let k := (j.1 + d - j₀.1) % d
    have hk : c^[k] j₀ = j := by
      apply Fin.ext
      rw [hval_c k]
      have h1 : (j₀.1 + (j.1 + d - j₀.1) % d) % d = (j₀.1 + (j.1 + d - j₀.1)) % d := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      rw [h1, show j₀.1 + (j.1 + d - j₀.1) = j.1 + d by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt j.2]
    rw [← hk]; exact hiter k
  by_cases hd1 : d = 1
  · subst hd1
    have huniq : Finset.univ = ({1} : Finset (Equiv.Perm (Fin 1))) := by
      ext σ; simp [Subsingleton.elim σ 1]
    rw [huniq, Finset.sum_singleton]
    simp [hM]
  · have hcne1 : c ≠ 1 := fun h ↦ by
      have hv := congrArg (fun σ : Equiv.Perm (Fin d) ↦ (σ ⟨0, hd⟩).1) h
      dsimp [c] at hv
      have hlt : 0 + 1 < d := by omega
      simp [hlt] at hv
    have hsum : ∑ σ : Equiv.Perm (Fin d),
          Equiv.Perm.sign σ •
            ∏ i : Fin d, (Matrix.scalar (Fin d) (X : Polynomial k) - M.map C) (σ i) i =
        Equiv.Perm.sign (1 : Equiv.Perm (Fin d)) •
          ∏ i : Fin d, (Matrix.scalar (Fin d) (X : Polynomial k) - M.map C) i i +
        Equiv.Perm.sign c •
          ∏ i : Fin d, (Matrix.scalar (Fin d) (X : Polynomial k) - M.map C) (c i) i := by
      rw [← Finset.sum_subset (s₁ := {1, c}) (Finset.subset_univ _)]
      · rw [Finset.sum_pair hcne1.symm]; simp
      · intro σ _ hnot
        rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
        rw [hterm σ hnot.1 hnot.2, smul_zero]
    rw [hsum, Equiv.Perm.sign_one, one_smul, Units.smul_def]
    have hdiag :
        ∏ i : Fin d, (Matrix.scalar (Fin d) (X : Polynomial k) - M.map C) i i = X ^ d := by
      have hfac (i : Fin d) :
          (Matrix.scalar (Fin d) (X : Polynomial k) - M.map C) i i = X := by
        simp only [Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply_eq,
          Matrix.map_apply, hM]
        split_ifs with h1 h2 h3
        · omega
        · simp
        · omega
        · simp
      rw [Finset.prod_congr rfl fun i _ ↦ hfac i, Finset.prod_const, Finset.card_fin]
    have hcyc_prod :
        ∏ i : Fin d, (Matrix.scalar (Fin d) (X : Polynomial k) - M.map C) (c i) i =
          (-1 : Polynomial k) ^ (d - 1) * (-C α) := by
      have hlast_mem : (⟨d - 1, by omega⟩ : Fin d) ∈ Finset.univ := Finset.mem_univ _
      rw [← Finset.mul_prod_erase _ _ hlast_mem]
      have hlast : (Matrix.scalar (Fin d) (X : Polynomial k) - M.map C)
          (c ⟨d - 1, by omega⟩) ⟨d - 1, by omega⟩ = -C α := by
        have hne : c ⟨d - 1, by omega⟩ ≠ ⟨d - 1, by omega⟩ := fun h ↦ by
          have hv := congrArg Fin.val h; dsimp [c] at hv
          have hnot : ¬ (d - 1) + 1 < d := by omega
          rw [dite_eq_right hnot] at hv; change (0 : ℕ) = d - 1 at hv; omega
        simp only [Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply, hne, ↓reduceIte,
          Matrix.map_apply, hM]
        have hnot : ¬ (d - 1) + 1 < d := by omega
        have hc0 : (c ⟨d - 1, by omega⟩).1 = 0 := by simp [c, hnot]
        simp [hnot, hc0]
      have hrest : ∀ i ∈ Finset.univ.erase (⟨d - 1, by omega⟩ : Fin d),
          (Matrix.scalar (Fin d) (X : Polynomial k) - M.map C) (c i) i = -1 := fun i hi ↦ by
        have hne_last : i ≠ ⟨d - 1, by omega⟩ := Finset.ne_of_mem_erase hi
        have hilt : i.1 + 1 < d := by
          have := i.2
          have : i.1 ≠ d - 1 := fun h ↦ hne_last (Fin.ext h)
          omega
        have hne : c i ≠ i := fun h ↦ by
          have hv := congrArg Fin.val h; dsimp [c] at hv; rw [dite_eq_left hilt] at hv
          dsimp at hv; omega
        have hci : (c i).1 = i.1 + 1 := by simp [c, hilt]
        simp [Matrix.sub_apply, Matrix.scalar_apply, hne, hM, hilt, hci]
      rw [hlast, Finset.prod_congr rfl hrest, Finset.prod_const, Finset.card_erase_of_mem hlast_mem,
        Finset.card_fin, mul_comm]
    have hsign_c : (Equiv.Perm.sign c : ℤ) = (-1 : ℤ) ^ (d - 1) := by
      have hsupp : c.support = Finset.univ := by
        ext i
        simp only [Equiv.Perm.mem_support, Finset.mem_univ, iff_true]
        intro h; have hv := congrArg Fin.val h; dsimp [c] at hv
        by_cases hlt : i.1 + 1 < d
        · rw [dite_eq_left hlt] at hv; change i.1 + 1 = i.1 at hv; omega
        · rw [dite_eq_right hlt] at hv; change 0 = i.1 at hv; have := i.2; omega
      have hcyc : c.IsCycle := by
        refine ⟨⟨0, hd⟩, ?_, fun y _ ↦ ?_⟩
        · intro h; have hv := congrArg Fin.val h; dsimp [c] at hv
          have hlt : 0 + 1 < d := by omega
          rw [dite_eq_left hlt] at hv; change 0 + 1 = 0 at hv; omega
        · refine ⟨(y.1 : ℤ), ?_⟩
          rw [zpow_natCast]
          have hval (k : ℕ) (hk : k < d) : (c ^ k) ⟨0, hd⟩ = ⟨k, hk⟩ := by
            induction k with
            | zero => simp
            | succ k ih =>
              rw [pow_succ', Equiv.Perm.mul_apply, ih (by omega)]
              apply Fin.ext; dsimp [c]; rw [dite_eq_left hk]
          exact hval y.1 y.2
      have hs := hcyc.sign
      rw [hsupp, Finset.card_fin] at hs
      rw [hs]
      push_cast
      have hpow : (-1 : ℤ) ^ d = (-1 : ℤ) ^ (d - 1) * (-1) := by
        rw [← pow_succ, Nat.sub_add_cancel hd]
      rw [hpow]; ring
    rw [hdiag, hcyc_prod, hsign_c, zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
      ← mul_assoc, ← mul_pow]
    simp [sub_eq_add_neg]

private lemma sum_roots_X_pow_sub_C_eq_zero (Fq : Type*) [Field Fq] [Finite Fq]
    {d : ℕ} (hd : 1 < d) (hnd : ¬ ringChar Fq ∣ d) (α : (AlgebraicClosure Fq)ˣ) :
    (((X ^ d - C (α : AlgebraicClosure Fq)).roots).map (brauerLiftVal Fq)).sum = 0 := by
  classical
  have _ : CharP (AlgebraicClosure Fq) (ringChar Fq) := charP_algebraicClosure Fq
  have hd0 : (d : AlgebraicClosure Fq) ≠ 0 := fun h0 ↦
    hnd ((CharP.cast_eq_zero_iff _ (ringChar Fq) d).mp h0)
  have hdpos : 0 < d := by omega
  let P1 : Polynomial (AlgebraicClosure Fq) := X ^ d - C 1
  have hP1sep : P1.Separable :=
    Polynomial.separable_X_pow_sub_C (1 : AlgebraicClosure Fq) hd0 one_ne_zero
  have hP1card : P1.roots.card = d := by
    rw [← (IsAlgClosed.splits P1).natDegree_eq_card_roots, Polynomial.natDegree_X_pow_sub_C]
  have hP1nodup : P1.roots.Nodup := Polynomial.nodup_roots hP1sep
  have hexω : ∃ ω ∈ P1.roots, ω ≠ 1 := by
    by_contra hall; push Not at hall
    have hle : P1.roots.card ≤ 1 := by
      rw [← Multiset.toFinset_card_of_nodup hP1nodup]
      exact (Finset.card_le_card fun a ha ↦ Finset.mem_singleton.mpr
        (hall a (Multiset.mem_toFinset.mp ha))).trans (by simp)
    omega
  obtain ⟨ω, hω, hω1⟩ := hexω
  have hωpow : ω ^ d = 1 := by
    have h0 := (Polynomial.mem_roots (Polynomial.monic_X_pow_sub_C 1 hdpos.ne').ne_zero).mp hω
    rwa [Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_C, sub_eq_zero] at h0
  have hω0 : ω ≠ 0 := fun h0 ↦ by rw [h0, zero_pow hdpos.ne'] at hωpow; exact zero_ne_one hωpow
  let uω : (AlgebraicClosure Fq)ˣ := Units.mk0 ω hω0
  have hζne1 : (brauerLiftHom Fq uω : ℂ) ≠ 1 := fun h1 ↦ by
    have hEq : uω = 1 := brauerLiftHom_injective Fq (Units.ext (by simpa using h1))
    exact hω1 (congrArg Units.val hEq)
  set R := (X ^ d - C (α : AlgebraicClosure Fq)).roots
  have hR_map : R.map (ω * ·) = R := by
    have hP0 : (X ^ d - C (α : AlgebraicClosure Fq) : Polynomial (AlgebraicClosure Fq)) ≠ 0 :=
      (Polynomial.monic_X_pow_sub_C _ hdpos.ne').ne_zero
    have hPsep : (X ^ d - C (α : AlgebraicClosure Fq)).Separable :=
      Polynomial.separable_X_pow_sub_C (α : AlgebraicClosure Fq) hd0 (Units.ne_zero α)
    have hnodup : R.Nodup := Polynomial.nodup_roots hPsep
    have hnodup' : (R.map (ω * ·)).Nodup :=
      hnodup.map fun a b hab ↦ mul_left_cancel₀ hω0 hab
    have hsub : R.map (ω * ·) ⊆ R := by
      intro y hy
      obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp hy
      have hxpow : x ^ d = α := by
        have h0 := (Polynomial.mem_roots hP0).mp hx
        rwa [Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
          Polynomial.eval_C, sub_eq_zero] at h0
      rw [Polynomial.mem_roots hP0, Polynomial.IsRoot.def, Polynomial.eval_sub,
        Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C, mul_pow, hωpow, one_mul,
        hxpow, sub_self]
    have hle : R.map (ω * ·) ≤ R := (Multiset.le_iff_subset hnodup').mpr hsub
    exact Multiset.eq_of_le_of_card_le hle (by simp)
  set S := (R.map (brauerLiftVal Fq)).sum
  have hmul : (brauerLiftHom Fq uω : ℂ) * S = S := by
    calc (brauerLiftHom Fq uω : ℂ) * S
        = ((R.map (brauerLiftVal Fq)).map ((brauerLiftVal Fq ω) * ·)).sum := by
          rw [Multiset.sum_map_mul_left, Multiset.map_id',
            show brauerLiftVal Fq ω = (brauerLiftHom Fq uω : ℂ) from brauerLiftVal_unit Fq uω]
      _ = ((R.map (ω * ·)).map (brauerLiftVal Fq)).sum := by
          rw [Multiset.map_map, Multiset.map_map]
          exact congrArg Multiset.sum (Multiset.map_congr rfl fun x _ ↦
            (brauerLiftVal_mul Fq ω x).symm)
      _ = S := by rw [hR_map]
  have hsub : ((brauerLiftHom Fq uω : ℂ) - 1) * S = 0 := by linear_combination hmul
  exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hζne1)

theorem repBrauerChar_monomialRep (Fq : Type*) [Field Fq] [Finite Fq]
    {H : Type*} [Group H] [Finite H] (hHp : ¬ ringChar Fq ∣ Nat.card H)
    (K : Subgroup H) (χ : K →* (AlgebraicClosure Fq)ˣ) (h : H) :
    repBrauerChar Fq (monomialRep (AlgebraicClosure Fq) K χ) h =
      Subgroup.indClassFun K (fun k ↦ (brauerLiftHom Fq (χ k) : ℂ)) h := by
  classical
  let _ : Fintype H := Fintype.ofFinite H
  let _ : Fintype (H ⧸ K) := Fintype.ofFinite (H ⧸ K)
  set L := AlgebraicClosure Fq
  set ρ := monomialRep L K χ
  -- Decompose `H ⧸ K` into orbits under `zpowers h`!
  let Z := Subgroup.zpowers h
  let orb (q : H ⧸ K) : Set (H ⧸ K) := MulAction.orbit Z q
  let orbSub (ω : MulAction.orbitRel.Quotient Z (H ⧸ K)) : Submodule L (H ⧸ K → L) :=
    Submodule.span L { v | ∃ q : H ⧸ K, Quotient.mk'' q = ω ∧ v = Pi.single q 1 }
  -- Prove by induction on a `zpowers h`-invariant Finset `S : Finset (H ⧸ K)` that the charpoly
  -- of `ρ h` on `span {e_q | q ∈ S}` has `brauerLiftVal`-sum equal to
  -- `∑ q ∈ S, if (out q)⁻¹ h (out q) ∈ K then brauerLiftHom (χ ⟨...⟩) else 0`!
  have hgen : ∀ (S : Finset (H ⧸ K)), (∀ q ∈ S, h • q ∈ S) →
      let W : Submodule L (H ⧸ K → L) :=
        Submodule.span L ((S : Set (H ⧸ K)).image fun q ↦ Pi.single q (1 : L))
      ∀ hW : W ≤ W.comap (ρ h),
        (((ρ h).restrict hW).charpoly.roots.map (brauerLiftVal Fq)).sum =
          ∑ q ∈ S, if hq : (Quotient.out q)⁻¹ * h * Quotient.out q ∈ K then
            (brauerLiftHom Fq (χ ⟨_, hq⟩) : ℂ) else 0 := by
    intro S
    obtain ⟨n, hn⟩ : ∃ n, S.card = n := ⟨_, rfl⟩
    induction n using Nat.strong_induction_on generalizing S with
    | _ n ih =>
      intro hS W hW
      rcases S.eq_empty_or_nonempty with rfl | ⟨q₀, hq₀⟩
      · have hWbot : W = ⊥ := by simp [W]
        have _ : Subsingleton W := by rw [hWbot]; infer_instance
        have hcp : ((ρ h).restrict hW).charpoly = 1 := by
          have hdim : finrank L W = 0 := Module.finrank_zero_of_subsingleton
          have hdeg : ((ρ h).restrict hW).charpoly.natDegree = 0 := by
            rw [← LinearMap.charpoly_toMatrix _ (Module.Free.chooseBasis L W),
              Matrix.charpoly_natDegree_eq_dim, ← Module.finrank_eq_card_chooseBasisIndex, hdim]
          exact Polynomial.eq_one_of_monic_natDegree_zero
            (((ρ h).restrict hW).charpoly_monic) hdeg
        simp [hcp]
      · have hper_ex : ∃ d : ℕ, 0 < d ∧ (h ^ d) • q₀ = q₀ := by
          refine ⟨orderOf h, orderOf_pos h, ?_⟩
          rw [pow_orderOf_eq_one, one_smul]
        let d := Nat.find hper_ex
        have hd_spec : 0 < d ∧ (h ^ d) • q₀ = q₀ := Nat.find_spec hper_ex
        have hd_min : ∀ k : ℕ, 0 < k → k < d → (h ^ k) • q₀ ≠ q₀ :=
          fun k hk hlt hEq ↦ Nat.find_min hper_ex hlt ⟨hk, hEq⟩
        have hd_dvd : d ∣ orderOf h := by
          have hrem : (h ^ (orderOf h % d)) • q₀ = q₀ := by
            have hdiv := (Nat.div_add_mod (orderOf h) d).symm
            have h1 : (h ^ orderOf h) • q₀ = q₀ := by rw [pow_orderOf_eq_one, one_smul]
            have hmul : ∀ m : ℕ, (h ^ (d * m)) • q₀ = q₀ := fun m ↦ by
              induction m with
              | zero => simp
              | succ m ihm =>
                rw [mul_add d m 1, mul_one, add_comm, pow_add, mul_smul, ihm, hd_spec.2]
            rw [hdiv, add_comm, pow_add, mul_smul, hmul] at h1
            exact h1
          by_contra hnd
          have hpos : 0 < orderOf h % d :=
            Nat.pos_of_ne_zero fun h0 ↦ hnd (Nat.dvd_of_mod_eq_zero h0)
          exact hd_min _ hpos (Nat.mod_lt _ hd_spec.1) hrem
        have hd_ndvd_p : ¬ ringChar Fq ∣ d := fun hp ↦
          hHp ((hp.trans hd_dvd).trans (orderOf_dvd_natCard h))
        let orbFun : Fin d → H ⧸ K := fun j ↦ (h ^ j.1) • q₀
        have horb_inj : Function.Injective orbFun := by
          intro a b hab
          wlog hle : a.1 ≤ b.1 generalizing a b
          · exact (this hab.symm (le_of_not_ge hle)).symm
          by_cases heq : a.1 = b.1
          · exact Fin.ext heq
          · exfalso
            have hsub : (h ^ (b.1 - a.1)) • q₀ = q₀ := by
              have h1 : (h ^ a.1)⁻¹ • ((h ^ b.1) • q₀) = (h ^ a.1)⁻¹ • ((h ^ a.1) • q₀) :=
                congrArg ((h ^ a.1)⁻¹ • ·) hab.symm
              rw [inv_smul_smul, ← mul_smul] at h1
              have h2 : (h ^ a.1)⁻¹ * h ^ b.1 = h ^ (b.1 - a.1) := by
                have hb : b.1 = a.1 + (b.1 - a.1) := by omega
                conv_lhs => rw [hb, pow_add]
                group
              rwa [h2] at h1
            exact hd_min (b.1 - a.1) (by omega) (by omega) hsub
        let O : Finset (H ⧸ K) := Finset.univ.image orbFun
        have hO_sub : O ⊆ S := by
          intro q hq
          obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hq
          change (h ^ j.1) • q₀ ∈ S
          induction j.1 with
          | zero => simpa using hq₀
          | succ k ihk => rw [pow_succ', mul_smul]; exact hS _ ihk
        have hO_stab : ∀ q ∈ O, h • q ∈ O := by
          intro q hq
          obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hq
          by_cases hj : j.1 + 1 < d
          · exact Finset.mem_image.mpr ⟨⟨j.1 + 1, hj⟩, Finset.mem_univ _, by
              simp [orbFun, pow_succ', mul_smul]⟩
          · refine Finset.mem_image.mpr ⟨⟨0, hd_spec.1⟩, Finset.mem_univ _, ?_⟩
            have hEq : j.1 + 1 = d := by omega
            simp only [orbFun, pow_zero, one_smul]
            rw [← mul_smul, ← pow_succ', hEq, hd_spec.2]
        have hO_surj : ∀ q ∈ O, h⁻¹ • q ∈ O := by
          intro q hq
          obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hq
          by_cases hj0 : j.1 = 0
          · refine Finset.mem_image.mpr ⟨⟨d - 1, by omega⟩, Finset.mem_univ _, ?_⟩
            simp only [orbFun, hj0, pow_zero, one_smul]
            have h1 : h • ((h ^ (d - 1)) • q₀) = q₀ := by
              rw [← mul_smul, ← pow_succ', Nat.sub_add_cancel hd_spec.1, hd_spec.2]
            exact eq_inv_smul_iff.mpr h1
          · refine Finset.mem_image.mpr ⟨⟨j.1 - 1, by omega⟩, Finset.mem_univ _, ?_⟩
            simp only [orbFun]
            have h1 : h • ((h ^ (j.1 - 1)) • q₀) = (h ^ j.1) • q₀ := by
              rw [← mul_smul, ← pow_succ', Nat.sub_add_cancel (by omega)]
            exact eq_inv_smul_iff.mpr h1
        let S' := S \ O
        have hS'_stab : ∀ q ∈ S', h • q ∈ S' := by
          intro q hq
          rw [Finset.mem_sdiff] at hq ⊢
          refine ⟨hS q hq.1, fun hmem ↦ hq.2 ?_⟩
          simpa [inv_smul_smul] using hO_surj (h • q) hmem
        have hO_card : O.card = d := by
          rw [Finset.card_image_of_injective _ horb_inj, Finset.card_fin]
        have hS'_card : S'.card < n := by
          have hle := Finset.card_le_card hO_sub
          rw [hO_card, hn] at hle
          have := hd_spec.1
          rw [Finset.card_sdiff_of_subset hO_sub, hO_card, hn]; omega
        let WO : Submodule L (H ⧸ K → L) :=
          Submodule.span L ((O : Set (H ⧸ K)).image fun q ↦ Pi.single q (1 : L))
        let WS' : Submodule L (H ⧸ K → L) :=
          Submodule.span L ((S' : Set (H ⧸ K)).image fun q ↦ Pi.single q (1 : L))
        have hsingle (g : H) (q : H ⧸ K) :
            ρ g (Pi.single q (1 : L)) =
              (χ ⟨(Quotient.out (g • q))⁻¹ * g * Quotient.out q, by
                rw [mul_assoc, ← QuotientGroup.eq]
                have h1 : ((g * Quotient.out q : H) : H ⧸ K) = g • q := by
                  rw [← smul_eq_mul, MulAction.Quotient.mk_smul_out]
                exact (QuotientGroup.out_eq' (g • q)).trans h1.symm⟩ : L) •
                Pi.single (g • q) (1 : L) := by
          ext r
          simp only [ρ, monomialRep, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
          by_cases hr : r = g • q
          · subst hr; simp [inv_smul_smul]
          · have hr' : g⁻¹ • r ≠ q := fun heq ↦ hr (by rw [← heq, smul_inv_smul])
            simp [hr, hr']
        have hstab_span (T : Finset (H ⧸ K)) (hT : ∀ q ∈ T, h • q ∈ T) :
            Submodule.span L ((T : Set (H ⧸ K)).image fun q ↦ Pi.single q (1 : L)) ≤
              (Submodule.span L ((T : Set (H ⧸ K)).image fun q ↦ Pi.single q (1 : L))).comap
                (ρ h) := by
          rw [Submodule.span_le]
          rintro _ ⟨q, hq, rfl⟩
          rw [SetLike.mem_coe, Submodule.mem_comap, hsingle h q]
          exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨h • q, hT q hq, rfl⟩)
        have hWO_stab := hstab_span O hO_stab
        have hWS'_stab := hstab_span S' hS'_stab
        have hdisj : Disjoint WO WS' := by
          rw [Submodule.disjoint_def]
          intro v hvO hvS'
          have hsupp (T : Finset (H ⧸ K)) (w : H ⧸ K → L)
              (hw : w ∈ Submodule.span L ((T : Set (H ⧸ K)).image fun q ↦ Pi.single q (1 : L))) :
              ∀ q, q ∉ T → w q = 0 := by
            have hle : Submodule.span L ((T : Set (H ⧸ K)).image fun q ↦ Pi.single q (1 : L)) ≤
                { toAddSubmonoid :=
                    { carrier := {w | ∀ q, q ∉ T → w q = 0}
                      add_mem' := fun ha hb q hq ↦ by simp [ha q hq, hb q hq]
                      zero_mem' := fun _ _ ↦ rfl }
                  smul_mem' := fun c _ ha q hq ↦ by simp [ha q hq] } := by
              rw [Submodule.span_le]
              rintro _ ⟨r, hr, rfl⟩ q hq
              exact Pi.single_eq_of_ne (fun heq : q = r ↦ hq (heq ▸ hr)) _
            exact hle hw
          ext q
          by_cases hqO : q ∈ O
          · exact hsupp S' v hvS' q (by simp [S', hqO])
          · exact hsupp O v hvO q hqO
        have hsup : WO ⊔ WS' = W := by
          rw [← Submodule.span_union, ← Set.image_union]
          congr 2
          ext q
          simp only [Set.mem_union, Finset.mem_coe, S', Finset.mem_sdiff]
          exact ⟨fun hq ↦ hq.elim (fun h ↦ hO_sub h) (fun h ↦ h.1),
            fun hq ↦ by by_cases hO : q ∈ O <;> simp [hO, hq]⟩
        let eProd : (WO × WS') ≃ₗ[L] W :=
          LinearEquiv.ofBijective
            ((Submodule.inclusion (hsup ▸ le_sup_left)).coprod
              (Submodule.inclusion (hsup ▸ le_sup_right)))
            ⟨fun ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ hxy ↦ by
              have hval : (x₁ : H ⧸ K → L) + y₁ = x₂ + y₂ := congrArg Subtype.val hxy
              have hsub : (x₁ : H ⧸ K → L) - x₂ = y₂ - y₁ := by
                ext q
                have hq := congrFun hval q
                simp only [Pi.add_apply, Pi.sub_apply] at hq ⊢
                linear_combination hq
              have hmem : (x₁ : H ⧸ K → L) - x₂ ∈ WO ⊓ WS' :=
                ⟨WO.sub_mem x₁.2 x₂.2, hsub ▸ WS'.sub_mem y₂.2 y₁.2⟩
              rw [hdisj.eq_bot, Submodule.mem_bot] at hmem
              have hx : x₁ = x₂ := Subtype.ext (sub_eq_zero.mp hmem)
              have hy : y₁ = y₂ := Subtype.ext (sub_eq_zero.mp (hsub.symm.trans hmem)).symm
              exact Prod.ext hx hy,
            fun ⟨z, hz⟩ ↦ by
              rw [← hsup, Submodule.mem_sup] at hz
              obtain ⟨x, hx, y, hy, rfl⟩ := hz
              exact ⟨(⟨x, hx⟩, ⟨y, hy⟩), Subtype.ext rfl⟩⟩
        have heProd_conj : eProd.symm.conj ((ρ h).restrict hW) =
            LinearMap.prodMap ((ρ h).restrict hWO_stab) ((ρ h).restrict hWS'_stab) := by
          apply LinearMap.ext; rintro ⟨x, y⟩
          apply eProd.injective
          apply Subtype.ext
          simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
            LinearEquiv.apply_symm_apply, LinearEquiv.symm_symm, LinearMap.prodMap_apply,
            LinearMap.restrict_apply]
          change ρ h ((x : H ⧸ K → L) + y) = ρ h x + ρ h y
          exact map_add _ _ _
        have hcp_split : ((ρ h).restrict hW).charpoly =
            ((ρ h).restrict hWO_stab).charpoly * ((ρ h).restrict hWS'_stab).charpoly := by
          rw [← eProd.symm.charpoly_conj, heProd_conj, LinearMap.charpoly_prodMap]
        have hα_mem : (Quotient.out q₀)⁻¹ * h ^ d * Quotient.out q₀ ∈ K := by
          rw [mul_assoc, ← QuotientGroup.eq]
          have h1 : ((h ^ d * Quotient.out q₀ : H) : H ⧸ K) = q₀ := by
            rw [← smul_eq_mul, MulAction.Quotient.mk_smul_out, hd_spec.2]
          exact (QuotientGroup.out_eq' q₀).trans h1.symm
        let α : Lˣ := χ ⟨(Quotient.out q₀)⁻¹ * h ^ d * Quotient.out q₀, hα_mem⟩
        let vfun : Fin d → WO := fun j ↦
          ⟨ρ (h ^ j.1) (Pi.single q₀ (1 : L)), by
            rw [hsingle]
            exact Submodule.smul_mem _ _
              (Submodule.subset_span
                ⟨orbFun j, Finset.mem_image_of_mem _ (Finset.mem_univ _), rfl⟩)⟩
        have hv_linIndep : LinearIndependent L vfun := by
          rw [Fintype.linearIndependent_iff]
          intro c hc j
          have hval := congrFun (congrArg Subtype.val hc) (orbFun j)
          simp only [Submodule.coe_sum, SetLike.val_smul, Finset.sum_apply, Pi.smul_apply,
            ZeroMemClass.coe_zero, Pi.zero_apply, vfun, hsingle, smul_eq_mul, Pi.single_apply]
            at hval
          rw [Finset.sum_eq_single j] at hval
          · change c j * (_ * if orbFun j = orbFun j then 1 else 0) = 0 at hval
            simp only [↓reduceIte, mul_one] at hval
            exact (mul_eq_zero.mp hval).resolve_right (Units.ne_zero _)
          · intro i _ hij
            have hne : orbFun j ≠ orbFun i := fun hEq ↦ hij (horb_inj hEq.symm)
            change c i * (_ * if orbFun j = orbFun i then 1 else 0) = 0
            simp only [hne, ↓reduceIte, mul_zero]
          · intro hmem; exact absurd (Finset.mem_univ j) hmem
        have hv_span : ⊤ ≤ Submodule.span L (Set.range vfun) := by
          intro x _
          have hxO := x.2
          have hle : WO ≤ (Submodule.span L (Set.range vfun)).map WO.subtype := by
            rw [Submodule.span_le]
            rintro _ ⟨q, hq, rfl⟩
            obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hq
            have hj := hsingle (h ^ j.1) q₀
            set u : Lˣ := χ ⟨(Quotient.out (orbFun j))⁻¹ * h ^ j.1 * Quotient.out q₀, by
              rw [mul_assoc, ← QuotientGroup.eq]
              have h1 : ((h ^ j.1 * Quotient.out q₀ : H) : H ⧸ K) = orbFun j := by
                rw [← smul_eq_mul, MulAction.Quotient.mk_smul_out]
              exact (QuotientGroup.out_eq' (orbFun j)).trans h1.symm⟩
            refine ⟨((u⁻¹ : Lˣ) : L) • vfun j,
              Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩), ?_⟩
            change ((u⁻¹ : Lˣ) : L) • (ρ (h ^ j.1) (Pi.single q₀ (1 : L))) =
              Pi.single (orbFun j) (1 : L)
            rw [hj, smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]
          obtain ⟨y, hy, hyx⟩ := hle hxO
          exact (Subtype.ext hyx) ▸ hy
        let eO : (Fin d → L) ≃ₗ[L] WO := (Basis.mk hv_linIndep hv_span).equivFun.symm
        have heO_single (j : Fin d) : eO (Pi.single j 1) = vfun j := by
          have h1 : (Basis.mk hv_linIndep hv_span).equivFun (vfun j) = Pi.single j 1 := by
            have hvj : vfun j = Basis.mk hv_linIndep hv_span j := by rw [Basis.coe_mk]
            rw [hvj]
            ext i
            rw [Basis.equivFun_apply, Basis.repr_self, Finsupp.single_apply, Pi.single_apply]
            by_cases hij : j = i <;> simp [hij, eq_comm]
          rw [← h1]; exact (Basis.mk hv_linIndep hv_span).equivFun.symm_apply_apply _
        have hWO_cp : ((ρ h).restrict hWO_stab).charpoly = X ^ d - C (α : L) := by
          rw [← eO.symm.charpoly_conj]
          refine charpoly_weighted_cycle hd_spec.1 (α : L) _ (fun j hj ↦ ?_) ?_
          · apply eO.injective
            simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
              LinearEquiv.symm_symm, LinearEquiv.apply_symm_apply, heO_single]
            apply Subtype.ext
            change ρ h (ρ (h ^ j.1) (Pi.single q₀ 1)) = ρ (h ^ (j.1 + 1)) (Pi.single q₀ 1)
            rw [← mul_apply_eq_comp, ← map_mul, pow_succ']
          · apply eO.injective
            simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
              LinearEquiv.symm_symm, LinearEquiv.apply_symm_apply, map_smul, heO_single]
            apply Subtype.ext
            change ρ h (ρ (h ^ (d - 1)) (Pi.single q₀ 1)) =
              (α : L) • ρ (h ^ 0) (Pi.single q₀ 1)
            rw [← mul_apply_eq_comp, ← map_mul, ← pow_succ', Nat.sub_add_cancel hd_spec.1,
              pow_zero, map_one, one_apply_eq_self, hsingle]
            simp only [hd_spec.2, α]
        have hcp_ne : ((ρ h).restrict hWO_stab).charpoly *
            ((ρ h).restrict hWS'_stab).charpoly ≠ 0 :=
          mul_ne_zero (LinearMap.charpoly_monic _).ne_zero (LinearMap.charpoly_monic _).ne_zero
        rw [hcp_split, Polynomial.roots_mul hcp_ne, Multiset.map_add, Multiset.sum_add,
          ih S'.card hS'_card S' rfl hS'_stab hWS'_stab, hWO_cp]
        have hS_union : S = O ∪ S' := by
          ext q; simp only [Finset.mem_union, S', Finset.mem_sdiff]
          exact ⟨fun hq ↦ by by_cases hO : q ∈ O <;> simp [hO, hq],
            fun hq ↦ hq.elim (fun h ↦ hO_sub h) (fun h ↦ h.1)⟩
        have hOS'_disj : Disjoint O S' := Finset.disjoint_sdiff
        rw [hS_union, Finset.sum_union hOS'_disj]
        congr 1
        by_cases hd1 : d = 1
        · have hO1 : O = {q₀} := by
            ext q
            simp only [O, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
            refine ⟨fun ⟨j, hj⟩ ↦ ?_, fun hq ↦ ⟨⟨0, hd_spec.1⟩, by simpa [orbFun] using hq.symm⟩⟩
            have hj0 : j.1 = 0 := by have := j.2; omega
            rw [← hj]; simp [orbFun, hj0]
          have hmemK : (Quotient.out q₀)⁻¹ * h * Quotient.out q₀ ∈ K := by
            simpa [hd1] using hα_mem
          rw [hO1, Finset.sum_singleton, dite_eq_left hmemK, hd1, pow_one, Polynomial.roots_X_sub_C,
            Multiset.map_singleton, Multiset.sum_singleton, brauerLiftVal_unit]
          congr 1; apply congrArg (brauerLiftHom Fq); apply congrArg χ; apply Subtype.ext
          simp [hd1]
        · have hdgt : 1 < d := by have := hd_spec.1; omega
          rw [sum_roots_X_pow_sub_C_eq_zero Fq hdgt hd_ndvd_p α]
          symm
          refine Finset.sum_eq_zero fun q hq ↦ ?_
          have hnotK : (Quotient.out q)⁻¹ * h * Quotient.out q ∉ K := by
            intro hmem
            have hfix : h • q = q := by
              rw [← QuotientGroup.out_eq' q, ← MulAction.Quotient.mk_smul_out, smul_eq_mul,
                QuotientGroup.eq]
              have hinv : (Quotient.out q)⁻¹ * h⁻¹ * Quotient.out q ∈ K := by
                have := inv_mem hmem
                simpa [mul_assoc] using this
              simpa [mul_assoc] using hinv
            obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hq
            have hq0fix : h • q₀ = q₀ := by
              have h1 : (h ^ j.1)⁻¹ • (h • ((h ^ j.1) • q₀)) = (h ^ j.1)⁻¹ • ((h ^ j.1) • q₀) :=
                congrArg ((h ^ j.1)⁻¹ • ·) hfix
              rw [inv_smul_smul, ← mul_smul, ← mul_smul] at h1
              have hcomm : (h ^ j.1)⁻¹ * h * h ^ j.1 = h := by
                rw [mul_assoc, (Commute.self_pow h j.1).eq, ← mul_assoc, inv_mul_cancel, one_mul]
              rwa [hcomm] at h1
            exact hd_min 1 one_pos hdgt (by simpa using hq0fix)
          simp [hnotK]
  have huniv_top : Submodule.span L
      (((Finset.univ : Finset (H ⧸ K)) : Set (H ⧸ K)).image fun q ↦ Pi.single q (1 : L)) = ⊤ := by
    rw [eq_top_iff]
    intro f _
    have hf : f = ∑ q : H ⧸ K, f q • Pi.single q (1 : L) := by
      ext r; simp [Finset.sum_apply, Pi.single_apply]
    rw [hf]
    exact Submodule.sum_mem _ fun q _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨q, Finset.mem_univ _, rfl⟩)
  let Wtop : Submodule L (H ⧸ K → L) :=
    Submodule.span L
      (((Finset.univ : Finset (H ⧸ K)) : Set (H ⧸ K)).image fun q ↦ Pi.single q (1 : L))
  have hW_top : Wtop ≤ Wtop.comap (ρ h) := by rw [show Wtop = ⊤ from huniv_top]; exact le_top
  have hgen_univ := hgen Finset.univ (fun _ _ ↦ Finset.mem_univ _) hW_top
  have heq_cp : ((ρ h).restrict hW_top).charpoly = (ρ h).charpoly := by
    let eTop : ↥Wtop ≃ₗ[L] (H ⧸ K → L) :=
      (LinearEquiv.ofEq _ _ huniv_top).trans Submodule.topEquiv
    rw [← eTop.charpoly_conj]
    rfl
  rw [repBrauerChar, ← heq_cp, hgen_univ, Subgroup.indClassFun_apply]

/-- Over an algebraically closed field `L` with `Invertible (|H| : L)`, every finite-dimensional
irreducible representation of a finite nilpotent group `H` is isomorphic to a `monomialRep`. -/
theorem exists_monomialRep_equiv_of_isIrreducible_of_isNilpotent
    {L : Type*} [Field L] [IsAlgClosed L] {H : Type*} [Group H] [Finite H] [Group.IsNilpotent H]
    (hHinv : (Nat.card H : L) ≠ 0) {V : Type*} [AddCommGroup V] [Module L V]
    [FiniteDimensional L V] (ρ : Representation L H V) [hρ : ρ.IsIrreducible] :
    ∃ (K : Subgroup H) (χ : K →* Lˣ), Nonempty (ρ.Equiv (monomialRep L K χ)) := by
  classical
  obtain ⟨n, hn⟩ : ∃ n, Nat.card H = n := ⟨_, rfl⟩
  induction n using Nat.strong_induction_on generalizing H V with
  | _ n ih =>
    have _ : Nontrivial V := hρ.nontrivial
    by_cases hcomm : ∀ g₁ g₂ : H, Commute (ρ g₁) (ρ g₂)
    · -- Schur's lemma: every `ρ g` is a scalar `χ g • 1`, and `finrank L V = 1`.
      have hscal : ∀ g : H, ∃ c : L, ρ g = c • (1 : Module.End L V) := fun g ↦ by
        let φ : Representation.IntertwiningMap ρ ρ :=
          (ρ g).intertwiningMap_of_isIntertwiningMap ρ ρ fun h v ↦ by
            simpa [mul_apply_eq_comp] using LinearMap.congr_fun (hcomm g h) v
        obtain ⟨c, hc⟩ :=
          (Representation.IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed
            (ρ := ρ)).2 φ
        refine ⟨c, LinearMap.ext fun v ↦ ?_⟩
        have hv := congrArg (fun f : Representation.IntertwiningMap ρ ρ ↦ f v) hc
        simpa [φ, Algebra.algebraMap_eq_smul_one] using hv.symm
      let χfun : H → L := fun g ↦ (hscal g).choose
      have hχfun (g : H) : ρ g = χfun g • (1 : Module.End L V) := (hscal g).choose_spec
      have hχ1 : χfun 1 = 1 := by
        obtain ⟨v, hv⟩ := exists_ne (0 : V)
        have h1 : χfun 1 • v = (1 : L) • v := by
          simpa [hχfun 1] using LinearMap.congr_fun (map_one ρ) v
        exact smul_left_injective L hv h1
      have hχmul (g₁ g₂ : H) : χfun (g₁ * g₂) = χfun g₁ * χfun g₂ := by
        obtain ⟨v, hv⟩ := exists_ne (0 : V)
        have h1 := LinearMap.congr_fun (map_mul ρ g₁ g₂) v
        simp only [hχfun, mul_apply_eq_comp, LinearMap.smul_apply, one_apply_eq_self,
          smul_smul] at h1
        exact smul_left_injective L hv h1
      have hχne0 (g : H) : χfun g ≠ 0 := fun h0 ↦ by
        have h1 := hχmul g g⁻¹
        rw [mul_inv_cancel, hχ1, h0, zero_mul] at h1
        exact one_ne_zero h1
      let χ : (⊤ : Subgroup H) →* Lˣ :=
        { toFun := fun g ↦ Units.mk0 (χfun g.1) (hχne0 g.1)
          map_one' := Units.ext hχ1
          map_mul' := fun a b ↦ Units.ext (hχmul a.1 b.1) }
      obtain ⟨v₀, hv₀⟩ := exists_ne (0 : V)
      have hspan_top : Submodule.span L {v₀} = ⊤ := by
        let W : Subrepresentation ρ :=
          { toSubmodule := Submodule.span L {v₀}
            apply_mem_toSubmodule := fun g _ hv ↦ by
              rw [hχfun g, LinearMap.smul_apply, one_apply_eq_self]
              exact Submodule.smul_mem _ _ hv }
        have hWne : W ≠ ⊥ := fun h ↦ hv₀ (by
          have hbot : W.toSubmodule = ⊥ := congrArg Subrepresentation.toSubmodule h
          have : v₀ ∈ (⊥ : Submodule L V) := by
            rw [← hbot]; exact Submodule.subset_span rfl
          exact (Submodule.mem_bot L).mp this)
        exact congrArg Subrepresentation.toSubmodule
          ((IsSimpleOrder.eq_bot_or_eq_top W).resolve_left hWne)
      let _ : Unique (H ⧸ (⊤ : Subgroup H)) :=
        ⟨⟨((1 : H) : H ⧸ (⊤ : Subgroup H))⟩, fun q ↦ QuotientGroup.induction_on q fun g ↦
          QuotientGroup.eq.mpr (Subgroup.mem_top _)⟩
      -- Build explicit `e : V ≃ₗ[L] (H ⧸ ⊤ → L)` via `v₀ ↦ const 1`!
      let bV : Basis Unit L V := Basis.mk (v := fun _ ↦ v₀)
        (linearIndependent_unique_iff.mpr hv₀) (by rw [Set.range_const, hspan_top])
      let e : V ≃ₗ[L] (H ⧸ (⊤ : Subgroup H) → L) :=
        bV.equiv (Pi.basisFun L (H ⧸ (⊤ : Subgroup H))) (Equiv.ofUnique Unit _)
      refine ⟨⊤, χ, ⟨Representation.Equiv.mk e fun g ↦ ?_⟩⟩
      apply bV.ext; intro u
      have hu : bV u = v₀ := by simp [bV]
      have hev : e v₀ = fun _ ↦ (1 : L) := by
        ext q
        have hq : q = default := Subsingleton.elim q default
        rw [hq, ← hu]
        simp [e, Pi.basisFun_apply]
      ext q
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, hu, hχfun g,
        LinearMap.smul_apply, one_apply_eq_self, map_smul, hev, Pi.smul_apply, smul_eq_mul,
        mul_one, monomialRep_apply]
      have hqeq : g⁻¹ • q = q := Subsingleton.elim _ _
      change χfun g = χfun ((Quotient.out q)⁻¹ * g * Quotient.out (g⁻¹ • q))
      rw [hqeq, hχmul, hχmul, mul_comm (χfun (Quotient.out q)⁻¹), mul_assoc, ← hχmul,
        inv_mul_cancel, hχ1, mul_one]
    · -- Non-abelian image: find normal `A` acting commutatively but not by scalars!
      have hZ : Subgroup.upperCentralSeriesStep ρ.ker ≠ ⊤ := fun h ↦
        hcomm fun g₁ g₂ ↦ ρ.commutatorElement_mem_ker_iff.mp <|
          (Subgroup.mem_upperCentralSeriesStep _ g₁).mp (h ▸ Subgroup.mem_top g₁) g₂
      obtain ⟨x, hx, hxZ⟩ := IsConcreteLE.exists_of_lt (lt_upperCentralSeriesStep hZ)
      let A := Subgroup.normalClosure ({x} : Set H)
      have hA_comm (a b : A) : Commute (ρ a) (ρ b) :=
        ρ.commutatorElement_mem_ker_iff.mp <|
          commutator_normalClosure_singleton_le hx (Subgroup.commutator_mem_commutator a.2 b.2)
      have _ : NeZero (Nat.card A : L) := ⟨fun h0 ↦ hHinv (by
        have hd : Nat.card A ∣ Nat.card H := Subgroup.card_subgroup_dvd_card A
        obtain ⟨k, hk⟩ := hd
        rw [hk, Nat.cast_mul, h0, zero_mul])⟩
      let ρA := ρ.comp A.subtype
      obtain ⟨W₀, hW₀⟩ := Representation.exists_isAtom ρA
      have hW₀irr : W₀.toRepresentation.IsIrreducible :=
        Representation.isIrreducible_toRepresentation_of_isAtom hW₀
      have hW₀comm : ∀ a b : A, Commute (W₀.toRepresentation a) (W₀.toRepresentation b) :=
        fun a b ↦ LinearMap.ext fun v ↦ Subtype.ext (LinearMap.congr_fun (hA_comm a b) v.1)
      have hLamEx :
          ∀ a : A, ∃ c : L, W₀.toRepresentation a = c • (1 : Module.End L W₀.toSubmodule) :=
        fun a ↦ by
          let φ : Representation.IntertwiningMap W₀.toRepresentation W₀.toRepresentation :=
            (W₀.toRepresentation a).intertwiningMap_of_isIntertwiningMap _ _ fun b v ↦ by
              simpa [mul_apply_eq_comp] using LinearMap.congr_fun (hW₀comm a b) v
          obtain ⟨c, hc⟩ :=
            (Representation.IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed
              (ρ := W₀.toRepresentation)).2 φ
          refine ⟨c, LinearMap.ext fun v ↦ ?_⟩
          have hv := congrArg (fun f : Representation.IntertwiningMap _ _ ↦ f v) hc
          simpa [φ, Algebra.algebraMap_eq_smul_one] using hv.symm
      let lamFun : A → L := fun a ↦ (hLamEx a).choose
      have hlamFun (a : A) : W₀.toRepresentation a = lamFun a • (1 : Module.End L W₀.toSubmodule) :=
        (hLamEx a).choose_spec
      have _ : Nontrivial W₀.toSubmodule := hW₀irr.nontrivial
      obtain ⟨w₀, hw₀⟩ := exists_ne (0 : W₀.toSubmodule)
      have hLam1 : lamFun 1 = 1 := by
        have h1 : lamFun 1 • w₀ = (1 : L) • w₀ := by
          simpa [hlamFun 1] using LinearMap.congr_fun (map_one W₀.toRepresentation) w₀
        exact smul_left_injective L hw₀ h1
      have hLamMul (a b : A) : lamFun (a * b) = lamFun a * lamFun b := by
        have h1 := LinearMap.congr_fun (map_mul W₀.toRepresentation a b) w₀
        simp only [hlamFun, mul_apply_eq_comp, LinearMap.smul_apply, one_apply_eq_self,
          smul_smul] at h1
        exact smul_left_injective L hw₀ h1
      have hLamNe0 (a : A) : lamFun a ≠ 0 := fun h0 ↦ by
        have h1 := hLamMul a a⁻¹
        rw [mul_inv_cancel, hLam1, h0, zero_mul] at h1; exact one_ne_zero h1
      let lam : A →* Lˣ :=
        { toFun := fun a ↦ Units.mk0 (lamFun a) (hLamNe0 a)
          map_one' := Units.ext hLam1
          map_mul' := fun a b ↦ Units.ext (hLamMul a b) }
      let Vlam : Submodule L V :=
        { carrier := {v | ∀ a : A, ρ a v = (lam a : L) • v}
          add_mem' := fun hv hw a ↦ by rw [map_add, hv a, hw a, smul_add]
          zero_mem' := fun a ↦ by simp
          smul_mem' := fun c _ hv a ↦ by rw [map_smul, hv a, smul_comm] }
      have hVlam_ne : Vlam ≠ ⊥ := fun h ↦ hw₀ (Subtype.ext (by
        have hmem : (w₀ : V) ∈ Vlam := fun a ↦ by
          have ha := congrArg Subtype.val (LinearMap.congr_fun (hlamFun a) w₀)
          simpa [lam, Subrepresentation.toRepresentation_apply, ρA] using ha
        rw [h, Submodule.mem_bot] at hmem; exact hmem))
      have hAnorm : A.Normal := Subgroup.normalClosure_normal
      let conjA (h : H) (a : A) : A :=
        ⟨h⁻¹ * a * h, by
          have := hAnorm.conj_mem' (a : H) a.2 h; simpa [mul_assoc] using this⟩
      let T : Subgroup H :=
        { carrier := {h | ∀ a : A, lam (conjA h a) = lam a}
          mul_mem' := fun {h₁ h₂} hh₁ hh₂ a ↦ by
            have hEq : conjA (h₁ * h₂) a = conjA h₂ (conjA h₁ a) :=
              Subtype.ext (by simp [conjA]; group)
            rw [hEq, hh₂, hh₁]
          one_mem' := fun a ↦ by congr 1; apply Subtype.ext; simp [conjA]
          inv_mem' := fun {h} hh a ↦ by
            have hEq : conjA h (conjA h⁻¹ a) = a := Subtype.ext (by simp [conjA]; group)
            rw [← hh (conjA h⁻¹ a), hEq] }
      have hT_ne : T ≠ ⊤ := by
        intro htop
        let Vsub : Subrepresentation ρ :=
          { toSubmodule := Vlam
            apply_mem_toSubmodule := fun h v hv a ↦ by
              have hTmem : h ∈ T := htop ▸ Subgroup.mem_top h
              have h1 := hv (conjA h a)
              rw [hTmem a] at h1
              calc ρ a (ρ h v) = ρ ((a : H) * h) v := by rw [map_mul, mul_apply_eq_comp]
                _ = ρ (h * (h⁻¹ * (a : H) * h)) v := by congr 1; group
                _ = ρ h (ρ (conjA h a) v) := by rw [map_mul, mul_apply_eq_comp]
                _ = (lam a : L) • ρ h v := by rw [h1, map_smul] }
        have hVtop : Vlam = ⊤ :=
          congrArg Subrepresentation.toSubmodule ((IsSimpleOrder.eq_bot_or_eq_top Vsub).resolve_left
            (fun hb ↦ hVlam_ne (congrArg Subrepresentation.toSubmodule hb)))
        refine hxZ fun g ↦ ρ.commutatorElement_mem_ker_iff.mpr ?_
        have hxmem : x ∈ A := Subgroup.subset_normalClosure (Set.mem_singleton x)
        have hxscal : ρ x = (lam ⟨x, hxmem⟩ : L) • (1 : Module.End L V) := LinearMap.ext fun v ↦
          (hVtop ▸ Submodule.mem_top : v ∈ Vlam) ⟨x, hxmem⟩
        rw [hxscal]
        ext v; simp
      let Vq (q : H ⧸ T) : Submodule L V := Vlam.map (ρ (Quotient.out q))
      have hVq_wt (q : H ⧸ T) (v : V) (hv : v ∈ Vq q) (a : A) :
          ρ a v = (lam (conjA (Quotient.out q) a) : L) • v := by
        obtain ⟨w, hw, rfl⟩ := hv
        calc ρ a (ρ (Quotient.out q) w)
            = ρ ((a : H) * Quotient.out q) w := by rw [map_mul, mul_apply_eq_comp]
          _ = ρ (Quotient.out q * (conjA (Quotient.out q) a : H)) w := by
              congr 2; simp [conjA]; group
          _ = ρ (Quotient.out q) (ρ (conjA (Quotient.out q) a) w) := by
              rw [map_mul, mul_apply_eq_comp]
          _ = (lam (conjA (Quotient.out q) a) : L) • ρ (Quotient.out q) w := by
              rw [hw, map_smul]
      have hVq_sep : ∀ {q₁ q₂ : H ⧸ T}, q₁ ≠ q₂ →
          ∃ a : A, (lam (conjA (Quotient.out q₁) a) : L) ≠ lam (conjA (Quotient.out q₂) a) := by
        intro q₁ q₂ hne
        by_contra hall; push Not at hall
        refine hne ?_
        rw [← QuotientGroup.out_eq' q₁, ← QuotientGroup.out_eq' q₂, QuotientGroup.eq]
        intro a
        have ha := Units.ext (hall (conjA (Quotient.out q₁)⁻¹ a))
        have h1 : conjA (Quotient.out q₁) (conjA (Quotient.out q₁)⁻¹ a) = a :=
          Subtype.ext (by simp [conjA]; group)
        have h2 : conjA (Quotient.out q₂) (conjA (Quotient.out q₁)⁻¹ a) =
            conjA ((Quotient.out q₁)⁻¹ * Quotient.out q₂) a :=
          Subtype.ext (by simp [conjA]; group)
        rw [h1, h2] at ha
        exact ha.symm
      have hVq_sum_zero : ∀ (s : Finset (H ⧸ T)) (f : H ⧸ T → V),
          (∀ q ∈ s, f q ∈ Vq q) → ∑ q ∈ s, f q = 0 → ∀ q ∈ s, f q = 0 := by
        intro s
        obtain ⟨m, hm⟩ : ∃ m, s.card = m := ⟨_, rfl⟩
        induction m using Nat.strong_induction_on generalizing s with
        | _ m ihm =>
          intro f hf hsum q₀ hq₀
          by_cases hm1 : s.card ≤ 1
          · have hs1 : s = {q₀} :=
              Finset.eq_singleton_iff_unique_mem.mpr
                ⟨hq₀, fun r hr ↦ Finset.card_le_one.mp hm1 r hr q₀ hq₀⟩
            rw [hs1, Finset.sum_singleton] at hsum; exact hsum
          · obtain ⟨q₁, hq₁, hne⟩ : ∃ q₁ ∈ s, q₁ ≠ q₀ := by
              have hlt : 1 < s.card := by omega
              obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hlt
              by_cases ha0 : a = q₀
              · exact ⟨b, hb, fun h ↦ hab (ha0.trans h.symm)⟩
              · exact ⟨a, ha, ha0⟩
            obtain ⟨a, ha⟩ := hVq_sep hne.symm
            set c : H ⧸ T → L := fun q ↦ (lam (conjA (Quotient.out q) a) : L)
            let g : H ⧸ T → V := fun q ↦ (c q - c q₁) • f q
            have hg_mem : ∀ q ∈ s.erase q₁, g q ∈ Vq q := fun q hq ↦
              Submodule.smul_mem _ _ (hf q (Finset.mem_of_mem_erase hq))
            have hg_sum : ∑ q ∈ s.erase q₁, g q = 0 := by
              have h1 : ρ a (∑ q ∈ s, f q) - c q₁ • ∑ q ∈ s, f q = 0 := by
                rw [hsum, map_zero, smul_zero, sub_self]
              rw [map_sum, Finset.smul_sum, ← Finset.sum_sub_distrib] at h1
              rw [← Finset.add_sum_erase _ _ hq₁] at h1
              have hq1_zero : ρ a (f q₁) - c q₁ • f q₁ = 0 := by
                rw [hVq_wt q₁ (f q₁) (hf q₁ hq₁) a, sub_self]
              rw [hq1_zero, zero_add] at h1
              rw [← h1]
              refine Finset.sum_congr rfl fun q hq ↦ ?_
              rw [hVq_wt q (f q) (hf q (Finset.mem_of_mem_erase hq)) a, ← sub_smul]
            have hcard_lt : (s.erase q₁).card < m := by
              rw [Finset.card_erase_of_mem hq₁, hm]; omega
            have hq0_mem : q₀ ∈ s.erase q₁ := Finset.mem_erase.mpr ⟨hne.symm, hq₀⟩
            have h0 := ihm (s.erase q₁).card hcard_lt (s.erase q₁) rfl g hg_mem hg_sum q₀ hq0_mem
            exact (smul_eq_zero.mp h0).resolve_left (sub_ne_zero.mpr ha)
      have hVq_indep : iSupIndep Vq := by
        rw [iSupIndep_def]
        intro q₀
        rw [Submodule.disjoint_def]
        intro v hv1 hv2
        have hv2' : v ∈ ⨆ q : {q : H ⧸ T // q ≠ q₀}, Vq q.1 := by
          simpa [iSup_subtype] using hv2
        rw [Submodule.mem_iSup_iff_exists_dfinsupp] at hv2'
        obtain ⟨g, hg_sum⟩ := hv2'
        let s : Finset (H ⧸ T) := insert q₀ (g.support.image Subtype.val)
        let f : H ⧸ T → V := fun q ↦
          if hq : q = q₀ then -v
          else (g ⟨q, hq⟩ : V)
        have hf_mem : ∀ q ∈ s, f q ∈ Vq q := fun q _ ↦ by
          dsimp only [f]
          split_ifs with hq
          · subst hq; exact Submodule.neg_mem _ hv1
          · exact (g ⟨q, hq⟩).2
        have hf_sum : ∑ q ∈ s, f q = 0 := by
          have hnot : q₀ ∉ g.support.image Subtype.val := by
            intro hmem
            obtain ⟨⟨r, hr⟩, _, hrq⟩ := Finset.mem_image.mp hmem
            exact hr hrq
          rw [Finset.sum_insert hnot]
          have h1 : f q₀ = -v := by simp [f]
          have h2 : ∑ q ∈ g.support.image Subtype.val, f q = v := by
            rw [Finset.sum_image (fun a _ b _ hab ↦ Subtype.ext hab)]
            rw [← hg_sum, DFinsupp.lsum_apply_apply, DFinsupp.sumAddHom_apply, DFinsupp.sum]
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            simp [f, r.2]
          rw [h1, h2, neg_add_cancel]
        have hneg := hVq_sum_zero s f hf_mem hf_sum q₀ (Finset.mem_insert_self _ _)
        simpa [f] using hneg
      have hVlam_Tstab : ∀ t : T, Vlam ≤ Vlam.comap (ρ t) := fun t v hv a ↦ by
        have h1 := hv (conjA t.1 a)
        rw [t.2 a] at h1
        calc ρ a (ρ t v) = ρ ((a : H) * t.1) v := by rw [map_mul, mul_apply_eq_comp]
          _ = ρ (t.1 * (conjA t.1 a : H)) v := by congr 2; simp [conjA]; group
          _ = ρ t (ρ (conjA t.1 a) v) := by rw [map_mul, mul_apply_eq_comp]
          _ = (lam a : L) • ρ t v := by rw [h1, map_smul]
      let ρT : Representation L T Vlam :=
        { toFun := fun t ↦ (ρ t.1).restrict (hVlam_Tstab t)
          map_one' := by ext ⟨v, hv⟩; simp
          map_mul' := fun t₁ t₂ ↦ by ext ⟨v, hv⟩; simp [map_mul, mul_apply_eq_comp] }
      have hU_Hstab (U : Submodule L Vlam) (hU : ∀ t : T, U ≤ U.comap (ρT t)) :
          ∀ h : H, (⨆ q : H ⧸ T, (U.map Vlam.subtype).map (ρ (Quotient.out q))) ≤
            (⨆ q : H ⧸ T, (U.map Vlam.subtype).map (ρ (Quotient.out q))).comap (ρ h) := by
        intro h
        refine iSup_le fun q ↦ ?_
        rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩
        rw [Submodule.mem_comap]
        have ht_mem : (Quotient.out (h • q))⁻¹ * h * Quotient.out q ∈ T := by
          rw [mul_assoc, ← QuotientGroup.eq]
          have h1 : ((h * Quotient.out q : H) : H ⧸ T) = h • q := by
            rw [← smul_eq_mul, MulAction.Quotient.mk_smul_out]
          exact (QuotientGroup.out_eq' (h • q)).trans h1.symm
        let t : T := ⟨(Quotient.out (h • q))⁻¹ * h * Quotient.out q, ht_mem⟩
        have hEq : ρ h (ρ (Quotient.out q) u.1) = ρ (Quotient.out (h • q)) (ρT t u).1 := by
          change ρ h (ρ (Quotient.out q) u.1) = ρ (Quotient.out (h • q)) (ρ t.1 u.1)
          rw [← mul_apply_eq_comp, ← mul_apply_eq_comp, ← map_mul, ← map_mul]
          congr 2; simp [t]; group
        change ρ h (ρ (Quotient.out q) u.1) ∈ _
        rw [hEq]
        exact Submodule.mem_iSup_of_mem (h • q) ⟨(ρT t u).1, ⟨ρT t u, hU t hu, rfl⟩, rfl⟩
      let q1T : H ⧸ T := ((1 : H) : H ⧸ T)
      have hVq_top : (⨆ q : H ⧸ T, Vq q) = ⊤ := by
        have htop_eq : (⨆ q : H ⧸ T, Vq q) =
            (⨆ q : H ⧸ T, ((⊤ : Submodule L Vlam).map Vlam.subtype).map (ρ (Quotient.out q))) := by
          refine iSup_congr fun q ↦ ?_
          rw [Submodule.map_top, Submodule.range_subtype]
        let W : Subrepresentation ρ :=
          { toSubmodule := ⨆ q : H ⧸ T, Vq q
            apply_mem_toSubmodule := fun h _ hv ↦ by
              rw [htop_eq] at hv ⊢
              exact hU_Hstab ⊤ (fun _ _ _ ↦ Submodule.mem_top) h hv }
        have hWne : W ≠ ⊥ := fun hb ↦ by
          have hbot : (⨆ q : H ⧸ T, Vq q) = ⊥ := congrArg Subrepresentation.toSubmodule hb
          have h1 : Vq q1T = ⊥ := by
            rw [← le_bot_iff, ← hbot]; exact le_iSup Vq q1T
          obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).mp hVlam_ne
          have hmem : ρ (Quotient.out q1T) v ∈ (⊥ : Submodule L V) := by
            rw [← h1]; exact ⟨v, hv, rfl⟩
          rw [Submodule.mem_bot] at hmem
          have hzero : v = 0 := by
            have := congrArg (ρ (Quotient.out q1T)⁻¹) hmem
            simpa [← mul_apply_eq_comp, ← map_mul] using this
          exact hv0 hzero
        exact congrArg Subrepresentation.toSubmodule
          ((IsSimpleOrder.eq_bot_or_eq_top W).resolve_left hWne)
      have hρT_irr : ρT.IsIrreducible := by
        have hVlam_nontriv : Nontrivial Vlam := by
          obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).mp hVlam_ne
          exact ⟨⟨⟨v, hv⟩, 0, fun h ↦ hv0 (congrArg Subtype.val h)⟩⟩
        have hBotNeTop : (⊥ : Subrepresentation ρT) ≠ ⊤ := fun h ↦ by
          obtain ⟨v, hv0⟩ := exists_ne (0 : Vlam)
          have hbt : (⊥ : Submodule L Vlam) = ⊤ := congrArg Subrepresentation.toSubmodule h
          have hmem : v ∈ (⊥ : Submodule L Vlam) := by
            rw [hbt]; exact Submodule.mem_top
          exact hv0 ((Submodule.mem_bot L).mp hmem)
        have _ : Nontrivial (Subrepresentation ρT) := ⟨⟨⊥, ⊤, hBotNeTop⟩⟩
        refine ⟨fun U ↦ ?_⟩
        by_cases hU0 : U = ⊥
        · exact Or.inl hU0
        · right
          let WU : Subrepresentation ρ :=
            { toSubmodule := ⨆ q : H ⧸ T, (U.toSubmodule.map Vlam.subtype).map (ρ (Quotient.out q))
              apply_mem_toSubmodule := fun h _ hv ↦ hU_Hstab U.toSubmodule
                (fun t u hu ↦ U.apply_mem_toSubmodule t hu) h hv }
          have hWUne : WU ≠ ⊥ := fun hb ↦ hU0 <| Subrepresentation.ext <| by
            have hbot : WU.toSubmodule = ⊥ := congrArg Subrepresentation.toSubmodule hb
            change U.toSubmodule = ⊥
            rw [Submodule.eq_bot_iff]
            intro u hu
            have hmem : ρ (Quotient.out q1T) u.1 ∈ (⊥ : Submodule L V) := by
              rw [← hbot]
              exact Submodule.mem_iSup_of_mem q1T ⟨u.1, ⟨u, hu, rfl⟩, rfl⟩
            rw [Submodule.mem_bot] at hmem
            have h0 : u.1 = 0 := by
              have := congrArg (ρ (Quotient.out q1T)⁻¹) hmem
              simpa [← mul_apply_eq_comp, ← map_mul] using this
            exact Subtype.ext h0
          have hWUtop : WU.toSubmodule = ⊤ :=
            congrArg Subrepresentation.toSubmodule
              ((IsSimpleOrder.eq_bot_or_eq_top WU).resolve_left hWUne)
          -- Intersect with `Vq q1T` using `hVq_indep` to conclude `U = ⊤`!
          refine Subrepresentation.ext (eq_top_iff.mpr fun u _ ↦ ?_)
          have hu_mem : ρ (Quotient.out q1T) u.1 ∈ WU.toSubmodule := by
            rw [hWUtop]; exact Submodule.mem_top
          rw [Submodule.mem_iSup_iff_exists_dfinsupp] at hu_mem
          obtain ⟨g, hg_sum⟩ := hu_mem
          let _ : Fintype (H ⧸ T) := Fintype.ofFinite (H ⧸ T)
          let f : H ⧸ T → V := fun q ↦
            if q = q1T then (g q1T : V) - ρ (Quotient.out q1T) u.1 else (g q : V)
          have hf_mem : ∀ q ∈ (Finset.univ : Finset (H ⧸ T)), f q ∈ Vq q := fun q _ ↦ by
            have hgq : (g q : V) ∈ Vq q := by
              obtain ⟨x, ⟨w, _, hwx⟩, hEq⟩ := (g q).2
              rw [← hwx] at hEq
              exact ⟨w.1, w.2, hEq⟩
            dsimp only [f]
            split_ifs with hq
            · subst hq; exact Submodule.sub_mem _ hgq ⟨u.1, u.2, rfl⟩
            · exact hgq
          have hf_sum : ∑ q : H ⧸ T, f q = 0 := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ q1T)]
            have h1 : f q1T = (g q1T : V) - ρ (Quotient.out q1T) u.1 := by simp [f]
            have h2 : ∑ q ∈ Finset.univ.erase q1T, f q =
                ∑ q ∈ Finset.univ.erase q1T, (g q : V) :=
              Finset.sum_congr rfl fun q hq ↦ by simp [f, Finset.ne_of_mem_erase hq]
            rw [h1, h2, sub_add_eq_add_sub,
              Finset.add_sum_erase _ (fun q ↦ (g q : V)) (Finset.mem_univ q1T)]
            have hsum_g : ∑ q : H ⧸ T, (g q : V) = ρ (Quotient.out q1T) u.1 := by
              rw [← hg_sum, DFinsupp.lsum_apply_apply, DFinsupp.sumAddHom_apply, DFinsupp.sum]
              exact (Finset.sum_subset (Finset.subset_univ _) fun q _ hnot ↦ by
                simp [DFinsupp.notMem_support_iff.mp hnot]).symm
            rw [hsum_g, sub_self]
          have hf1 := hVq_sum_zero Finset.univ f hf_mem hf_sum q1T (Finset.mem_univ q1T)
          simp only [f, ↓reduceIte, sub_eq_zero] at hf1
          obtain ⟨x, ⟨w, hwU, hwx⟩, hw_eq⟩ := (g q1T).2
          rw [← hwx] at hw_eq
          have hw_eq' : w.1 = u.1 := by
            have h1 := congrArg (ρ (Quotient.out q1T)⁻¹) (hw_eq.trans hf1)
            simpa [← mul_apply_eq_comp, ← map_mul] using h1
          exact (Subtype.ext hw_eq') ▸ hwU
      -- Apply IH to `ρT` on `T < H`!
      have hT_card_lt : Nat.card T < n :=
        hn ▸ (Subgroup.card_lt_of_lt (lt_top_iff_ne_top.mpr hT_ne)).trans_eq Subgroup.card_top
      have hT_inv : (Nat.card T : L) ≠ 0 := fun h0 ↦ hHinv (by
        obtain ⟨k, hk⟩ := Subgroup.card_subgroup_dvd_card T
        rw [hk, Nat.cast_mul, h0, zero_mul])
      obtain ⟨L₀, χ₀, ⟨eT⟩⟩ := ih (Nat.card T) hT_card_lt hT_inv ρT rfl
      -- Lift `L₀ ≤ T` to `K := L₀.map T.subtype ≤ H` and build `monomialRep L K χK ≃ ρ`!
      let K : Subgroup H := L₀.map T.subtype
      let eLK : L₀ ≃* K := Subgroup.equivMapOfInjective L₀ T.subtype T.subtype_injective
      let χK : K →* Lˣ := χ₀.comp eLK.symm.toMonoidHom
      let q1L0 : T ⧸ L₀ := ((1 : T) : T ⧸ L₀)
      let v₁ : V := (eT.symm (Pi.single q1L0 (1 : L)) : Vlam).1
      have hv₁_ne : v₁ ≠ 0 := fun h0 ↦ by
        have h1 : eT.toLinearEquiv.symm (Pi.single q1L0 (1 : L)) = 0 := Subtype.ext h0
        have h2 := congrArg eT.toLinearEquiv h1
        rw [LinearEquiv.apply_symm_apply, map_zero] at h2
        have h3 := congrFun h2 q1L0
        simp at h3
      have hv₁_K : ∀ k : K, ρ k.1 v₁ = (χK k : L) • v₁ := fun k ↦ by
        set l : L₀ := eLK.symm k
        have hkl : (l.1 : H) = k.1 :=
          congrArg (fun x : K ↦ (x : H)) (eLK.apply_symm_apply k)
        have hsingle : monomialRep L L₀ χ₀ l.1 (Pi.single q1L0 (1 : L)) =
            (χ₀ l : L) • Pi.single q1L0 (1 : L) := by
          ext q
          simp only [monomialRep_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
          have hl1 : l.1⁻¹ • q1L0 = q1L0 := by
            change ((l.1⁻¹ * 1 : T) : T ⧸ L₀) = ((1 : T) : T ⧸ L₀)
            rw [mul_one, QuotientGroup.eq]; simp
          by_cases hq : q = q1L0
          · subst hq
            simp only [hl1, ↓reduceIte, mul_one]
            let x₀ : T := Quotient.out q1L0
            have hout1 : x₀ ∈ L₀ := by
              have hEq : (x₀ : T ⧸ L₀) = ((1 : T) : T ⧸ L₀) := QuotientGroup.out_eq' q1L0
              rw [QuotientGroup.eq, mul_one, inv_mem_iff] at hEq
              exact hEq
            let u : L₀ := ⟨x₀, hout1⟩
            have hconj :
                (⟨x₀⁻¹ * l.1 * x₀, _⟩ : L₀) = u⁻¹ * l * u := Subtype.ext rfl
            rw [show (⟨(Quotient.out q1L0)⁻¹ * l.1 * Quotient.out q1L0, _⟩ : L₀) =
                u⁻¹ * l * u from hconj,
              map_mul, map_mul, map_inv, mul_comm (χ₀ u)⁻¹, mul_assoc, inv_mul_cancel, mul_one]
          · have hq' : l.1⁻¹ • q ≠ q1L0 := fun h1 ↦ hq (by
              have := congrArg (l.1 • ·) h1
              rw [smul_inv_smul] at this
              have hlpos : l.1 • q1L0 = q1L0 := by
                change ((l.1 * 1 : T) : T ⧸ L₀) = ((1 : T) : T ⧸ L₀)
                rw [mul_one, QuotientGroup.eq]; simp
              rwa [hlpos] at this)
            simp [hq, hq']
        have hinter := LinearMap.congr_fun (eT.symm.isIntertwining' l.1)
          (Pi.single q1L0 (1 : L))
        simp only [LinearMap.comp_apply, hsingle, map_smul] at hinter
        have hval := congrArg Subtype.val hinter
        simpa [ρT, v₁, hkl, χK, l] using hval.symm
      -- Build the surjective `H`-intertwiner `Φ : monomialRep L K χK → V`!
      let _ : Fintype (H ⧸ K) := Fintype.ofFinite (H ⧸ K)
      let _ : Fintype (H ⧸ T) := Fintype.ofFinite (H ⧸ T)
      let _ : Fintype (T ⧸ L₀) := Fintype.ofFinite (T ⧸ L₀)
      let Φ : (H ⧸ K → L) →ₗ[L] V :=
        { toFun := fun f ↦ ∑ q : H ⧸ K, f q • ρ (Quotient.out q) v₁
          map_add' := fun f₁ f₂ ↦ by simp [add_smul, Finset.sum_add_distrib]
          map_smul' := fun c f ↦ by simp [Finset.smul_sum, smul_smul] }
      have hΦ_inter : ∀ h : H, Φ ∘ₗ monomialRep L K χK h = ρ h ∘ₗ Φ := fun h ↦ by
        refine (Pi.basisFun L (H ⧸ K)).ext fun q ↦ ?_
        simp only [LinearMap.comp_apply, Pi.basisFun_apply]
        have hΦs (r : H ⧸ K) : Φ (Pi.single r (1 : L)) = ρ (Quotient.out r) v₁ := by
          simp [Φ, Pi.single_apply]
        have hms : monomialRep L K χK h (Pi.single q (1 : L)) =
            (χK ⟨(Quotient.out (h • q))⁻¹ * h * Quotient.out q, by
              rw [mul_assoc, ← QuotientGroup.eq]
              have h1 : ((h * Quotient.out q : H) : H ⧸ K) = h • q := by
                rw [← smul_eq_mul, MulAction.Quotient.mk_smul_out]
              exact (QuotientGroup.out_eq' (h • q)).trans h1.symm⟩ : L) •
              Pi.single (h • q) (1 : L) := by
          ext r
          simp only [monomialRep_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
          by_cases hr : r = h • q
          · subst hr; simp [inv_smul_smul]
          · have hr' : h⁻¹ • r ≠ q := fun heq ↦ hr (by rw [← heq, smul_inv_smul])
            simp [hr, hr']
        rw [hms, map_smul, hΦs, hΦs, ← map_smul, ← hv₁_K]
        simp only [← mul_apply_eq_comp, ← map_mul]
        congr 2; group
      have hΦ_surj : Function.Surjective Φ := by
        let R : Subrepresentation ρ :=
          { toSubmodule := LinearMap.range Φ
            apply_mem_toSubmodule := fun h _ ⟨f, hf⟩ ↦
              ⟨monomialRep L K χK h f, by
                rw [← LinearMap.comp_apply, hΦ_inter h, LinearMap.comp_apply, hf]⟩ }
        let q1K : H ⧸ K := ((1 : H) : H ⧸ K)
        have hRne : R ≠ ⊥ := fun hb ↦ by
          have hbot : LinearMap.range Φ = ⊥ := congrArg Subrepresentation.toSubmodule hb
          have hmem : ρ (Quotient.out q1K) v₁ ∈ (⊥ : Submodule L V) := by
            rw [← hbot]
            exact ⟨Pi.single q1K 1, by simp [Φ, Pi.single_apply]⟩
          rw [Submodule.mem_bot] at hmem
          have h0 : v₁ = 0 := by
            have := congrArg (ρ (Quotient.out q1K)⁻¹) hmem
            simpa [← mul_apply_eq_comp, ← map_mul] using this
          exact hv₁_ne h0
        have hRtop : LinearMap.range Φ = ⊤ :=
          congrArg Subrepresentation.toSubmodule
            ((IsSimpleOrder.eq_bot_or_eq_top R).resolve_left hRne)
        exact LinearMap.range_eq_top.mp hRtop
      have hdim_eq : finrank L (H ⧸ K → L) = finrank L V := by
        have hVdim : finrank L V = Fintype.card (H ⧸ T) * finrank L Vlam := by
          have h1 := DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top hVq_indep hVq_top
          have eDS : (⨁ q : H ⧸ T, Vq q) ≃ₗ[L] V :=
            LinearEquiv.ofBijective (DirectSum.coeLinearMap Vq) h1
          rw [← eDS.finrank_eq, Module.finrank_directSum]
          have hqdim (q : H ⧸ T) : finrank L (Vq q) = finrank L Vlam := by
            let eq : Vlam ≃ₗ[L] Vq q :=
              LinearEquiv.ofInjective ((ρ (Quotient.out q)).domRestrict Vlam)
                (fun a b hab ↦ Subtype.ext <| by
                  have h1 := congrArg (ρ (Quotient.out q)⁻¹) hab
                  simpa [← mul_apply_eq_comp, ← map_mul] using h1)
                |>.trans (LinearEquiv.ofEq _ _ (by
                  ext v; simp [Vq]))
            exact eq.finrank_eq.symm
          simp [hqdim]
        have hVlam_dim : finrank L Vlam = Fintype.card (T ⧸ L₀) := by
          rw [eT.toLinearEquiv.finrank_eq, finrank_pi]
        have hcard_mul : Fintype.card (H ⧸ K) = Fintype.card (H ⧸ T) * Fintype.card (T ⧸ L₀) := by
          have h1 : Nat.card (H ⧸ K) = K.index := rfl
          have h2 : Nat.card (H ⧸ T) = T.index := rfl
          have h3 : Nat.card (T ⧸ L₀) = L₀.index := rfl
          rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
            h1, h2, h3]
          have hK_le : K ≤ T := Subgroup.map_subtype_le L₀
          have hL0_eq : L₀ = K.subgroupOf T :=
            (Subgroup.comap_map_eq_self_of_injective T.subtype_injective L₀).symm
          rw [hL0_eq, mul_comm]
          exact (Subgroup.relIndex_mul_index hK_le).symm
        rw [finrank_pi, hVdim, hVlam_dim, hcard_mul]
      have hΦ_bij : Function.Bijective Φ :=
        ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim_eq).mpr hΦ_surj, hΦ_surj⟩
      let eΦ : (H ⧸ K → L) ≃ₗ[L] V := LinearEquiv.ofBijective Φ hΦ_bij
      refine ⟨K, χK, ⟨(Representation.Equiv.mk eΦ hΦ_inter).symm⟩⟩

theorem repBrauerChar_mem_virtualCharacters_of_isNilpotent_coprime
    (Fq : Type*) [Field Fq] [Finite Fq] {H V : Type*} [Group H] [Finite H] [Group.IsNilpotent H]
    (hHp : ¬ ringChar Fq ∣ Nat.card H)
    [AddCommGroup V] [Module (AlgebraicClosure Fq) V]
    [FiniteDimensional (AlgebraicClosure Fq) V]
    (ρ : Representation (AlgebraicClosure Fq) H V) :
    repBrauerChar Fq ρ ∈ virtualCharacters ℂ H := by
  have _ : CharP (AlgebraicClosure Fq) (ringChar Fq) := charP_algebraicClosure Fq
  have hHinv : (Nat.card H : AlgebraicClosure Fq) ≠ 0 := fun h0 ↦
    hHp ((CharP.cast_eq_zero_iff _ (ringChar Fq) (Nat.card H)).mp h0)
  have _ : NeZero (Nat.card H : AlgebraicClosure Fq) := ⟨hHinv⟩
  obtain ⟨d, hd⟩ : ∃ d, finrank (AlgebraicClosure Fq) V = d := ⟨_, rfl⟩
  induction d using Nat.strong_induction_on generalizing V with
  | _ d ih =>
    by_cases hd0 : d = 0
    · subst hd0
      have _ : Subsingleton V := Module.finrank_zero_iff.mp hd
      have hzero : repBrauerChar Fq ρ = 0 := funext fun g ↦ by
        have hcp : (ρ g).charpoly = 1 := by
          have hdeg : (ρ g).charpoly.natDegree = 0 := by
            rw [← LinearMap.charpoly_toMatrix _ (Module.Free.chooseBasis (AlgebraicClosure Fq) V),
              Matrix.charpoly_natDegree_eq_dim, ← Module.finrank_eq_card_chooseBasisIndex, hd]
          exact Polynomial.eq_one_of_monic_natDegree_zero (ρ g).charpoly_monic hdeg
        simp [repBrauerChar, hcp]
      rw [hzero]; exact AddSubgroup.zero_mem _
    have _ : Nontrivial V :=
      Module.nontrivial_of_finrank_pos (by omega : 0 < finrank (AlgebraicClosure Fq) V)
    obtain ⟨W, hW⟩ := Representation.exists_isAtom ρ
    have hWirr : W.toRepresentation.IsIrreducible :=
      Representation.isIrreducible_toRepresentation_of_isAtom hW
    obtain ⟨K, χ, ⟨eW⟩⟩ :=
      exists_monomialRep_equiv_of_isIrreducible_of_isNilpotent hHinv W.toRepresentation
    have hW_mem : repBrauerChar Fq W.toRepresentation ∈ virtualCharacters ℂ H := by
      have hEq : repBrauerChar Fq W.toRepresentation =
          Subgroup.indClassFun K (fun k ↦ (brauerLiftHom Fq (χ k) : ℂ)) :=
        funext fun h ↦ (repBrauerChar_of_equiv Fq eW h).trans
          (repBrauerChar_monomialRep Fq hHp K χ h)
      rw [hEq]
      refine Subgroup.indClassFun_mem_virtualCharacters K ?_
      let ψ : K →* ℂˣ := (brauerLiftHom Fq).comp χ
      let ρψ : Representation ℂ K ℂ :=
        { toFun := fun k ↦ (ψ k : ℂ) • (LinearMap.id : ℂ →ₗ[ℂ] ℂ)
          map_one' := by ext; simp
          map_mul' := fun a b ↦ by ext; simp [map_mul, mul_smul]; ring }
      let Vψ : FDRep ℂ K := FDRep.of ρψ
      have hchar : (fun k : K ↦ (brauerLiftHom Fq (χ k) : ℂ)) = Vψ.character := funext fun k ↦ by
        simp [FDRep.character, Vψ, ρψ, ψ]
      rw [hchar]; exact character_mem_virtualCharacters Vψ
    have _ : Nontrivial W.toSubmodule := hWirr.nontrivial
    have hW_pos : 0 < finrank (AlgebraicClosure Fq) W.toSubmodule :=
      Module.finrank_pos (M := W.toSubmodule)
    let ρQ : Representation (AlgebraicClosure Fq) H (V ⧸ W.toSubmodule) :=
      { toFun := fun h ↦ W.toSubmodule.mapQ W.toSubmodule (ρ h) (W.apply_mem_toSubmodule h)
        map_one' := by ext v; simp [Submodule.mapQ_apply]
        map_mul' := fun a b ↦ by ext v; simp [Submodule.mapQ_apply, map_mul, mul_apply_eq_comp] }
    have hQ_lt : finrank (AlgebraicClosure Fq) (V ⧸ W.toSubmodule) < d := by
      have := Submodule.finrank_quotient_add_finrank W.toSubmodule; omega
    have hQ_mem := ih _ hQ_lt ρQ rfl
    have hadd : repBrauerChar Fq ρ =
        repBrauerChar Fq W.toRepresentation + repBrauerChar Fq ρQ := funext fun g ↦ by
      simp only [Pi.add_apply, repBrauerChar]
      have hcp := LinearMap.charpoly_eq_charpoly_restrict_mul_charpoly_mapQ W.toSubmodule (ρ g)
        (W.apply_mem_toSubmodule g)
      rw [hcp, Polynomial.roots_mul (mul_ne_zero (LinearMap.charpoly_monic _).ne_zero
        (LinearMap.charpoly_monic _).ne_zero), Multiset.map_add, Multiset.sum_add]
      rfl
    rw [hadd]; exact AddSubgroup.add_mem _ hW_mem hQ_mem


end PaperLib.NumberTheory.Iwasawa.SouleChernTower.ModularMonomialRep
