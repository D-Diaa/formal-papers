/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.FieldTheory.FunctionField.LogCartier
public import PaperLib.GroupTheory.FiniteAbelian.PrimaryUlm
public import TauCeti.FieldTheory.FunctionField.ConstantExtension.FractionField
public import TauCeti.RingTheory.TensorProduct.Reduced

/-!
# The $p$-Rank of Algebraic Function Fields and the Hasse–Witt–Cartier Theorem

Let $\Omega$ be an algebraically closed field of prime characteristic $p$ and $E / \Omega$ an
algebraic function field of one variable of genus $g$. The *$p$-rank* $\gamma_p(E / \Omega)$ is
the $p$-rank $r_p(\mathrm{Cl}^0(E)) = v_p(|\mathrm{Cl}^0(E)[p]|)$ of the degree-zero divisor class
group $\mathrm{Cl}^0(E)$. For a geometrically reduced function field $F / k$ with exact constant
field $k$, the *geometric $p$-rank* is $\gamma_p(\mathrm{Frac}(F \otimes_k \overline{k}) /
\overline{k})$.

This module proves, unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), the Hasse–Witt / Cartier rank theorem identifying the $p$-rank over an algebraically
closed field of prime characteristic $p$ with the stable Cartier rank:
$$
  \gamma_p(E / \Omega) = \mathrm{rk}(C^g) = \dim_{\Omega} \mathrm{im}(C^g),
$$
where $C$ is the regular Cartier operator on $H^0(C, \Omega^1) = \Omega_E(0)$.

## Main definitions

* `PaperLib.FunctionField.algClosedPRank`: the $p$-rank $r_p(\mathrm{Cl}^0(E))$ of a function
  field $E / \Omega$ over an algebraically closed constant field $\Omega$.
* `PaperLib.FunctionField.geometricPRank`: the geometric $p$-rank of a geometrically reduced
  function field $F / k$ with exact constants, defined on
  $\mathrm{Frac}(F \otimes_k \overline{k}) / \overline{k}$.

## Main results

* `PaperLib.FunctionField.algClosedPRank_eq_cartierRank`: the Hasse–Witt / Cartier rank theorem
  $\gamma_p(E / \Omega) = \mathrm{cartierRank}\;\Omega\;E\;p\;g$.
* `PaperLib.FunctionField.algClosedPRank_le_genus`,
  `PaperLib.FunctionField.algClosedPRank_ratFunc`,
  `PaperLib.FunctionField.geometricPRank_le_genus`,
  `PaperLib.FunctionField.geometricPRank_ratFunc`,
  `PaperLib.FunctionField.algClosedPRank_eq_of_ringEquiv`: upper bounds by the genus, vanishing on
  rational function fields, and isomorphism invariance.
* `PaperLib.FunctionField.algClosedPRank_ratFunc_algebraicClosure_zmod_three`,
  `PaperLib.FunctionField.algClosedPRank_artinSchreierMonomial_functionField_three_two`: concrete
  $p$-rank evaluations on $\overline{\mathbb{F}_3}(X)$ and the supersingular Artin–Schreier curve
  $y^3 - y = x^2$ over $\overline{\mathbb{F}_3}$.

## References

* H. Hasse and E. Witt, *Zyklische unverzweigte Erweiterungskörper vom Primzahlgrade $p$ über einem
  algebraischen Funktionenkörper der Charakteristik $p$*, Monatsh. Math. Phys. **43** (1936),
  477–492, `doi:10.1007/bf01707628`.
* D. Subrao, *The $p$-rank of Artin–Schreier curves*, Manuscripta Math. **16** (1975), 169–193,
  `doi:10.1007/bf01181639`.
* G. D. Villa Salvador, *Topics in the Theory of Algebraic Function Fields*, Birkhäuser Boston,
  2006, `doi:10.1007/0-8176-4515-2`.
* J. W. P. Hirschfeld, G. Korchmáros, and F. Torres, *Algebraic Curves over a Finite Field*,
  Princeton University Press, 2008, `doi:10.1515/9781400847419`.

## Tags

function field, p-rank, Hasse-Witt invariant, Cartier operator, Lang-Steinberg
-/

public section

noncomputable section

namespace PaperLib.FunctionField

open Module TauCeti TauCeti.AlgebraicGeometry TauCeti.IsFunctionField PaperLib.FunctionField
open scoped _root_.IntermediateField TensorProduct

section Definitions

attribute [local instance] Algebra.TensorProduct.rightAlgebra
  Algebra.TensorProduct.right_isScalarTower

/-- The *$p$-rank* $\gamma_p(E / \Omega) = r_p(\mathrm{Cl}^0(E))$ of an algebraic function field
$E / \Omega$ over an algebraically closed constant field $\Omega$. -/
@[expose] def algClosedPRank {Ω E : Type*} [Field Ω] [Field E] [Algebra Ω E]
    (hE : IsFunctionField Ω E) (p : ℕ) : ℕ :=
  AddCommGroup.pRank (Divisor.degreeClass hE).ker p

/-- Definitional unfolding of `PaperLib.FunctionField.algClosedPRank`. -/
theorem algClosedPRank_def {Ω E : Type*} [Field Ω] [Field E] [Algebra Ω E]
    (hE : IsFunctionField Ω E) (p : ℕ) :
    algClosedPRank hE p = AddCommGroup.pRank (Divisor.degreeClass hE).ker p := (rfl)

/-- The *geometric $p$-rank* of a geometrically reduced algebraic function field $F / k$ with
exact constant field $k$, defined as the $p$-rank of the constant extension
$\mathrm{Frac}(F \otimes_k \overline{k}) / \overline{k}$. -/
@[expose] def geometricPRank {k F : Type*} [Field k] [Field F] [Algebra k F]
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    [Algebra.IsGeometricallyReduced k F] (p : ℕ) : ℕ :=
  let _ := isDomain_tensorProduct_of_isGeometricallyReduced hex (AlgebraicClosure k)
  algClosedPRank (hF.fractionRing_tensorProduct (K := AlgebraicClosure k) hex) p

/-- Definitional unfolding of `PaperLib.FunctionField.geometricPRank`. -/
theorem geometricPRank_def {k F : Type*} [Field k] [Field F] [Algebra k F]
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    [Algebra.IsGeometricallyReduced k F] (p : ℕ) :
    geometricPRank hF hex p =
      let _ := isDomain_tensorProduct_of_isGeometricallyReduced hex (AlgebraicClosure k)
      algClosedPRank (hF.fractionRing_tensorProduct (K := AlgebraicClosure k) hex) p := (rfl)

end Definitions

section SemilinearFittingAndLangSteinberg

/-! ### Fitting decomposition and Lang–Steinberg fixed-point count for $\varphi^{-1}$-semilinear -/

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

private lemma frobeniusEquiv_pow_apply {Ω : Type*} [Field Ω] [IsAlgClosed Ω]
    (p : ℕ) [Fact p.Prime] [CharP Ω p] (k : ℕ) (a : Ω) :
    (((frobeniusEquiv Ω p).symm.symm : Ω ≃+* Ω) ^ k) a = a ^ (p ^ k) := by
  induction k generalizing a with
  | zero => simp
  | succ k ih =>
    rw [pow_succ]
    change (((frobeniusEquiv Ω p).symm.symm : Ω ≃+* Ω) ^ k)
      ((frobeniusEquiv Ω p).symm.symm a) = a ^ (p ^ (k + 1))
    have h1 : (frobeniusEquiv Ω p).symm.symm a = a ^ p := rfl
    rw [h1, ih, ← pow_mul, ← pow_succ']

private lemma ringEquiv_symm_pow_apply_pow {R : Type*} [Semiring R] (σ : R ≃+* R) :
    ∀ (k : ℕ) (a : R), (σ.symm ^ k) ((σ ^ k) a) = a
  | 0, _ => rfl
  | k + 1, a => by
    rw [pow_succ, pow_succ']
    change (σ.symm ^ k) (σ.symm (σ ((σ ^ k) a))) = a
    rw [RingEquiv.symm_apply_apply, ringEquiv_symm_pow_apply_pow σ k a]

/-- Every $\varphi^{-1}$-semilinear automorphism of a nontrivial finite-dimensional vector space
over an algebraically closed field of characteristic $p$ admits a nonzero fixed vector. -/
private lemma exists_fixed_nonzero_of_semilinearEquiv {Ω V : Type*} [Field Ω] [IsAlgClosed Ω]
    [AddCommGroup V] [Module Ω V] [FiniteDimensional Ω V] [Nontrivial V]
    (p : ℕ) [Fact p.Prime] [CharP Ω p]
    (T : V ≃ₛₗ[(((frobeniusEquiv Ω p).symm : Ω ≃+* Ω) : Ω →+* Ω)] V) :
    ∃ e₀ : V, e₀ ≠ 0 ∧ T e₀ = e₀ := by
  classical
  have hp : p.Prime := Fact.out
  let σ : Ω ≃+* Ω := (frobeniusEquiv Ω p).symm
  -- Step 1: Pick a nonzero vector `v₀` and find the minimal linear dependence among `T^j v₀`.
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : V)
  let P (m : ℕ) : Prop := ¬ LinearIndependent Ω (fun i : Fin m ↦ (⇑T)^[i.1] v₀)
  have hP_top : P (Module.finrank Ω V + 1) := fun hli ↦ by
    have hcard := hli.fintype_card_le_finrank
    rw [Fintype.card_fin] at hcard
    omega
  let m : ℕ := Nat.find ⟨Module.finrank Ω V + 1, hP_top⟩
  have hm_spec : P m := Nat.find_spec ⟨Module.finrank Ω V + 1, hP_top⟩
  have hm_min : ∀ k < m, ¬ P k := fun k hk ↦ Nat.find_min ⟨Module.finrank Ω V + 1, hP_top⟩ hk
  have hm_ne0 : m ≠ 0 := fun hm0 ↦ hm_spec (hm0 ▸ linearIndependent_empty_type)
  have hm_ne1 : m ≠ 1 := fun hm1 ↦ hm_spec <| by
    rw [hm1]
    refine Fintype.linearIndependent_iff.mpr fun g hg i ↦ ?_
    fin_cases i
    have h0 : g 0 • v₀ = 0 := by simpa using hg
    exact (smul_eq_zero.mp h0).resolve_right hv₀
  obtain ⟨d, hmd⟩ : ∃ d, m = d + 1 := Nat.exists_eq_succ_of_ne_zero hm_ne0
  have hd_pos : 0 < d := by omega
  have hb₀_li : LinearIndependent Ω (fun i : Fin d ↦ (⇑T)^[i.1] v₀) :=
    not_not.mp (hm_min d (by omega))
  have hmem_span : (⇑T)^[d] v₀ ∈ Submodule.span Ω (Set.range fun i : Fin d ↦ (⇑T)^[i.1] v₀) := by
    by_contra hnot
    apply hm_spec
    rw [hmd]
    refine Fintype.linearIndependent_iff.mpr fun g hg i ↦ ?_
    have hg' : ∑ j : Fin d, g j.castSucc • (⇑T)^[j.1] v₀ + g (Fin.last d) • (⇑T)^[d] v₀ = 0 := by
      rw [Fin.sum_univ_castSucc] at hg
      exact hg
    have hglast : g (Fin.last d) = 0 := by
      by_contra hne
      apply hnot
      have heq : (⇑T)^[d] v₀ =
          ∑ j : Fin d, (-(g (Fin.last d))⁻¹ * g j.castSucc) • (⇑T)^[j.1] v₀ := by
        have h1 : g (Fin.last d) • (⇑T)^[d] v₀ =
            -∑ j : Fin d, g j.castSucc • (⇑T)^[j.1] v₀ := eq_neg_of_add_eq_zero_right hg'
        rw [← inv_smul_smul₀ hne ((⇑T)^[d] v₀), h1]
        simp only [← Finset.sum_neg_distrib, Finset.smul_sum, smul_neg, neg_smul,
          smul_smul, neg_mul]
      rw [heq]
      exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
    rw [hglast, zero_smul, add_zero] at hg'
    refine Fin.lastCases hglast (fun j ↦ ?_) i
    exact Fintype.linearIndependent_iff.mp hb₀_li (fun j ↦ g j.castSucc) hg' j
  let bSpan := Basis.span hb₀_li
  let c (j : Fin d) : Ω := bSpan.repr ⟨(⇑T)^[d] v₀, hmem_span⟩ j
  have hc_eq : (⇑T)^[d] v₀ = ∑ j : Fin d, c j • (⇑T)^[j.1] v₀ := by
    have hrepr := congrArg Subtype.val (bSpan.sum_repr ⟨(⇑T)^[d] v₀, hmem_span⟩)
    rw [Submodule.coe_sum] at hrepr
    exact hrepr.symm.trans (Finset.sum_congr rfl fun j _ ↦ by simp [c, bSpan, Basis.span_apply])
  -- Step 2: Bijectivity of `T` and minimality of `d` force `c 0 ≠ 0`.
  have hc0_ne : c ⟨0, hd_pos⟩ ≠ 0 := by
    intro hc0
    obtain ⟨d', hd'⟩ : ∃ d', d = d' + 1 := Nat.exists_eq_succ_of_ne_zero hd_pos.ne'
    subst hd'
    have hsum : (⇑T)^[d' + 1] v₀ = ∑ j : Fin d', c j.succ • (⇑T)^[j.1 + 1] v₀ := by
      rw [hc_eq, Fin.sum_univ_succ (fun j : Fin (d' + 1) ↦ c j • (⇑T)^[j.1] v₀),
        show (0 : Fin (d' + 1)) = ⟨0, hd_pos⟩ from rfl, hc0, zero_smul, zero_add]
      exact Finset.sum_congr rfl fun _ _ ↦ rfl
    have hback := congrArg T.symm hsum
    have hleft : T.symm ((⇑T)^[d' + 1] v₀) = (⇑T)^[d'] v₀ := by
      rw [Function.iterate_succ_apply']
      exact T.symm_apply_apply _
    have hright : T.symm (∑ j : Fin d', c j.succ • (⇑T)^[j.1 + 1] v₀) =
        ∑ j : Fin d', σ.symm (c j.succ) • (⇑T)^[j.1] v₀ := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_smulₛₗ, Function.iterate_succ_apply', T.symm_apply_apply]
      rfl
    rw [hleft, hright] at hback
    have hsum0 : ∑ i : Fin (d' + 1),
        (if hi : i.1 < d' then σ.symm (c ⟨i.1 + 1, Nat.succ_lt_succ hi⟩) else -1) •
          (⇑T)^[i.1] v₀ = 0 := by
      rw [Fin.sum_univ_castSucc (fun i : Fin (d' + 1) ↦
        (if hi : i.1 < d' then σ.symm (c ⟨i.1 + 1, Nat.succ_lt_succ hi⟩) else -1) •
          (⇑T)^[i.1] v₀)]
      have hlast : (if hi : (Fin.last d').1 < d' then
          σ.symm (c ⟨(Fin.last d').1 + 1, Nat.succ_lt_succ hi⟩) else (-1 : Ω)) = -1 := by simp
      have hcongr : ∑ j : Fin d',
          (if hi : (Fin.castSucc j).1 < d' then
            σ.symm (c ⟨(Fin.castSucc j).1 + 1, Nat.succ_lt_succ hi⟩) else (-1 : Ω)) •
            (⇑T)^[(Fin.castSucc j).1] v₀ =
          ∑ j : Fin d', σ.symm (c j.succ) • (⇑T)^[j.1] v₀ :=
        Finset.sum_congr rfl fun j _ ↦ by simp only [Fin.val_castSucc, j.2, ↓reduceDIte]; rfl
      rw [hlast, neg_one_smul, hcongr, ← hback]
      exact add_neg_cancel _
    have hcontra := Fintype.linearIndependent_iff.mp hb₀_li _ hsum0 (Fin.last d')
    simp at hcontra
  -- Step 3: Solve the semilinear recurrence via a nonzero root `t` of `Q(X)` in `Ω`.
  let Q : Polynomial Ω :=
    Polynomial.X ^ (p ^ d - 1) -
      ∑ j : Fin d, Polynomial.C ((σ.symm ^ (j.1 + 1)) (c j)) * Polynomial.X ^ (p ^ j.1 - 1)
  have hpd_gt : 1 < p ^ d := one_lt_pow₀ hp.one_lt hd_pos.ne'
  have hQ_coeff0 : Q.coeff 0 = -(σ.symm ^ 1) (c ⟨0, hd_pos⟩) := by
    dsimp only [Q]
    rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow, ite_eq_right_iff.mpr (fun _ ↦ by omega),
      zero_sub, Polynomial.finsetSum_coeff]
    congr 1
    rw [Finset.sum_eq_single ⟨0, hd_pos⟩]
    · simp
    · intro j _ hj0
      have hpj : 1 < p ^ j.1 := one_lt_pow₀ hp.one_lt
        (Nat.pos_of_ne_zero fun h ↦ hj0 (Fin.ext h)).ne'
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        ite_eq_right_iff.mpr (fun _ ↦ by omega), mul_zero]
    · intro h
      exact (h (Finset.mem_univ _)).elim
  have hQ_deg : Q.natDegree = p ^ d - 1 := by
    dsimp only [Q]
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
    · rw [Polynomial.natDegree_X_pow]
    · rw [Polynomial.natDegree_X_pow]
      refine (Polynomial.natDegree_sum_le _ _).trans_lt ?_
      rw [Finset.fold_max_lt]
      refine ⟨by omega, fun j _ ↦ (Polynomial.natDegree_C_mul_le _ _).trans_lt ?_⟩
      rw [Polynomial.natDegree_X_pow]
      have hp_lt : p ^ j.1 < p ^ d := Nat.pow_lt_pow_right hp.one_lt j.2
      omega
  obtain ⟨t, ht_root⟩ := IsAlgClosed.exists_root Q
    (Polynomial.natDegree_pos_iff_degree_pos.mp (by rw [hQ_deg]; omega)).ne'
  rw [Polynomial.IsRoot] at ht_root
  have ht_ne0 : t ≠ 0 := fun ht0 ↦ by
    rw [ht0, ← Polynomial.coeff_zero_eq_eval_zero, hQ_coeff0] at ht_root
    simp [hc0_ne] at ht_root
  have ht_eq : t ^ (p ^ d) = ∑ j : Fin d, (σ.symm ^ (j.1 + 1)) (c j) * t ^ (p ^ j.1) := by
    have hev := congrArg (· * t) ht_root
    dsimp only [Q] at hev
    rw [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
      ← Polynomial.coe_evalRingHom, map_sum (Polynomial.evalRingHom t),
      sub_mul, zero_mul, sub_eq_zero, ← pow_succ, Nat.sub_add_cancel (by omega),
      Finset.sum_mul] at hev
    rw [hev]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [mul_assoc, ← pow_succ, Nat.sub_add_cancel (Nat.one_le_pow _ _ hp.pos)]
  -- Step 4: Assemble the coefficients `x k` and verify `e₀ ≠ 0` and `T e₀ = e₀`.
  let x (k : Fin d) : Ω :=
    ∑ i ∈ Finset.range (k.1 + 1),
      if hi : i < d then (σ ^ (k.1 - i)) (c ⟨i, hi⟩) * (σ ^ (k.1 + 1 - i)) t else 0
  have hx_last : x ⟨d - 1, by omega⟩ = t := by
    apply (σ.symm ^ d).injective
    have hidx1 : (⟨d - 1, by omega⟩ : Fin d).1 + 1 = d := by dsimp; omega
    rw [frobeniusEquiv_pow_apply p d t, ht_eq]
    dsimp only [x]
    rw [hidx1, map_sum (σ.symm ^ d : Ω ≃+* Ω), ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [dite_eq_left j.2, map_mul]
    congr 1
    · calc
        (σ.symm ^ d) ((σ ^ (d - 1 - j.1)) (c ⟨j.1, j.2⟩))
            = (σ.symm ^ ((j.1 + 1) + (d - 1 - j.1))) ((σ ^ (d - 1 - j.1)) (c j)) := by
              congr 2; omega
        _ = (σ.symm ^ (j.1 + 1)) ((σ.symm ^ (d - 1 - j.1)) ((σ ^ (d - 1 - j.1)) (c j))) := by
              rw [pow_add]; rfl
        _ = (σ.symm ^ (j.1 + 1)) (c j) := by rw [ringEquiv_symm_pow_apply_pow]
    · calc
        (σ.symm ^ d) ((σ ^ (d - j.1)) t)
            = (σ.symm ^ (j.1 + (d - j.1))) ((σ ^ (d - j.1)) t) := by
              congr 2; omega
        _ = (σ.symm ^ j.1) ((σ.symm ^ (d - j.1)) ((σ ^ (d - j.1)) t)) := by
              rw [pow_add]; rfl
        _ = t ^ (p ^ j.1) := by rw [ringEquiv_symm_pow_apply_pow, frobeniusEquiv_pow_apply]
  have hx_zero : x ⟨0, hd_pos⟩ = σ (x ⟨d - 1, by omega⟩) * c ⟨0, hd_pos⟩ := by
    rw [hx_last]
    simp [x, hd_pos, mul_comm]
  have hx_succ (k : ℕ) (hk : k + 1 < d) :
      x ⟨k + 1, hk⟩ = σ (x ⟨k, by omega⟩) + σ (x ⟨d - 1, by omega⟩) * c ⟨k + 1, hk⟩ := by
    rw [hx_last]
    dsimp only [x]
    rw [Finset.sum_range_succ, map_sum (σ : Ω ≃+* Ω), add_comm,
      add_comm _ (σ t * c ⟨k + 1, hk⟩)]
    have hhead : (if hi : k + 1 < d then (σ ^ (k + 1 - (k + 1))) (c ⟨k + 1, hi⟩) *
        (σ ^ (k + 1 + 1 - (k + 1))) t else 0) = σ t * c ⟨k + 1, hk⟩ := by
      rw [dite_eq_left hk]
      simp [pow_zero, pow_one, mul_comm]
    rw [hhead]
    refine congrArg (σ t * c ⟨k + 1, hk⟩ + ·) (Finset.sum_congr rfl fun i hi ↦ ?_)
    have hilt : i < k + 1 := Finset.mem_range.mp hi
    rw [dite_eq_left (by omega : i < d), dite_eq_left (by omega : i < d), map_mul]
    congr 1
    · rw [show k + 1 - i = (k - i) + 1 by omega, pow_succ']; rfl
    · rw [show k + 1 + 1 - i = (k + 1 - i) + 1 by omega, pow_succ']; rfl
  let e₀ : V := ∑ j : Fin d, x j • (⇑T)^[j.1] v₀
  have he₀_ne : e₀ ≠ 0 := fun he₀ ↦
    ht_ne0 (hx_last ▸ Fintype.linearIndependent_iff.mp hb₀_li x he₀ ⟨d - 1, by omega⟩)
  have he₀_fix : T e₀ = e₀ := by
    have hTe₀ : T e₀ = ∑ j : Fin d, σ (x j) • (⇑T)^[j.1 + 1] v₀ := by
      simp only [e₀, map_sum, map_smulₛₗ, Function.iterate_succ_apply']; rfl
    rw [hTe₀]
    obtain ⟨d', hd'⟩ : ∃ d', d = d' + 1 := Nat.exists_eq_succ_of_ne_zero hd_pos.ne'
    subst hd'
    dsimp only [e₀]
    rw [Fin.sum_univ_castSucc (fun j : Fin (d' + 1) ↦ σ (x j) • (⇑T)^[j.1 + 1] v₀),
      Fin.sum_univ_succ (fun j : Fin (d' + 1) ↦ x j • (⇑T)^[j.1] v₀)]
    simp only [Fin.val_castSucc, Fin.val_last, hc_eq, Finset.smul_sum, smul_smul,
      Fin.val_zero, Fin.val_succ]
    rw [Fin.sum_univ_succ
      (fun j : Fin (d' + 1) ↦ (σ (x (Fin.last d')) * c j) • (⇑T)^[j.1] v₀)]
    simp only [Fin.val_zero, Fin.val_succ, Function.iterate_zero, id_eq]
    calc
      (∑ j : Fin d', σ (x j.castSucc) • (⇑T)^[j.1 + 1] v₀) +
          ((σ (x (Fin.last d')) * c 0) • v₀ +
            ∑ j : Fin d', (σ (x (Fin.last d')) * c j.succ) • (⇑T)^[j.1 + 1] v₀)
          = (σ (x (Fin.last d')) * c 0) • v₀ +
              ∑ j : Fin d',
                (σ (x j.castSucc) + σ (x (Fin.last d')) * c j.succ) • (⇑T)^[j.1 + 1] v₀ := by
            rw [add_left_comm, ← Finset.sum_add_distrib]
            simp only [add_smul]
      _ = x 0 • v₀ + ∑ j : Fin d', x j.succ • (⇑T)^[j.1 + 1] v₀ := by
            congr 1
            · exact congrArg (· • v₀) hx_zero.symm
            · refine Finset.sum_congr rfl fun j _ ↦ ?_
              exact congrArg (· • (⇑T)^[j.1 + 1] v₀) (hx_succ j.1 (by omega)).symm
  exact ⟨e₀, he₀_ne, he₀_fix⟩

/-- Lifting a fixed vector across the quotient by a $1$-dimensional $T$-fixed line via an
Artin–Schreier root $X^p - X - a^p = 0$ over an algebraically closed field $\Omega$. -/
private lemma exists_fixed_lift_of_quotient_fixed {Ω V : Type*} [Field Ω] [IsAlgClosed Ω]
    [AddCommGroup V] [Module Ω V] (p : ℕ) [Fact p.Prime] [CharP Ω p]
    (T : V ≃ₛₗ[(((frobeniusEquiv Ω p).symm : Ω ≃+* Ω) : Ω →+* Ω)] V)
    {e₀ : V} (he₀_fix : T e₀ = e₀)
    (hL : Submodule.span Ω ({e₀} : Set V) ≤
      Submodule.comap (T : V →ₛₗ[(((frobeniusEquiv Ω p).symm : Ω ≃+* Ω) : Ω →+* Ω)] V)
        (Submodule.span Ω ({e₀} : Set V)))
    {q : V ⧸ Submodule.span Ω ({e₀} : Set V)}
    (hq : Submodule.mapQ (Submodule.span Ω ({e₀} : Set V)) (Submodule.span Ω ({e₀} : Set V))
      (T : V →ₛₗ[(((frobeniusEquiv Ω p).symm : Ω ≃+* Ω) : Ω →+* Ω)] V) hL q = q) :
    ∃ v : V, Submodule.Quotient.mk v = q ∧ T v = v := by
  have hp : p.Prime := Fact.out
  let σ : Ω ≃+* Ω := (frobeniusEquiv Ω p).symm
  let L : Submodule Ω V := Submodule.span Ω ({e₀} : Set V)
  obtain ⟨w, hw⟩ := Submodule.Quotient.mk_surjective L q
  have hTw : Submodule.Quotient.mk (T w - w) = (0 : V ⧸ L) := by
    rw [Submodule.Quotient.mk_sub, sub_eq_zero]
    have h1 : Submodule.mapQ L L (T : V →ₛₗ[(σ : Ω →+* Ω)] V) hL (Submodule.Quotient.mk w) =
        Submodule.Quotient.mk (T w) := rfl
    rw [← h1, hw, hq, ← hw]
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp ((Submodule.Quotient.mk_eq_zero L).mp hTw)
  obtain ⟨lam, hlam⟩ := IsAlgClosed.exists_root
    (Polynomial.X ^ p - Polynomial.X - Polynomial.C (a ^ p))
    (Polynomial.natDegree_pos_iff_degree_pos.mp <| by
      have hdeg : (Polynomial.X ^ p - Polynomial.X - Polynomial.C (a ^ p) :
          Polynomial Ω).natDegree = p := by
        rw [sub_sub, Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
        · rw [Polynomial.natDegree_X_pow]
        · rw [Polynomial.natDegree_X_pow]
          exact (Polynomial.natDegree_add_le _ _).trans_lt
            (max_lt (by rw [Polynomial.natDegree_X]; exact hp.one_lt)
              (by rw [Polynomial.natDegree_C]; exact hp.pos))
      rw [hdeg]; exact hp.pos).ne'
  rw [Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_sub, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hlam
  have hσ_lam : σ lam - lam = -a := σ.symm.injective <| by
    have hσ_symm (x : Ω) : σ.symm x = x ^ p := rfl
    rw [map_sub, map_neg, RingEquiv.symm_apply_apply, hσ_symm, hσ_symm, ← hlam]
    ring
  refine ⟨w + lam • e₀, ?_, ?_⟩
  · rw [Submodule.Quotient.mk_add, (Submodule.Quotient.mk_eq_zero L).mpr
      (Submodule.smul_mem L lam (Submodule.mem_span_singleton_self e₀)), add_zero, hw]
  · rw [map_add, map_smulₛₗ, he₀_fix, ← sub_eq_zero]
    calc
      T w + σ lam • e₀ - (w + lam • e₀)
          = (T w - w) + (σ lam - lam) • e₀ := by rw [sub_smul]; abel
      _ = a • e₀ + (-a) • e₀ := by rw [← ha, hσ_lam]
      _ = 0 := by rw [neg_smul, add_neg_cancel]

private lemma exists_fixed_basis_of_semilinearEquiv {Ω : Type*} [Field Ω] [IsAlgClosed Ω]
    (p : ℕ) [Fact p.Prime] [CharP Ω p] :
    ∀ (r : ℕ) (V : Type*) [AddCommGroup V] [Module Ω V] [FiniteDimensional Ω V],
      Module.finrank Ω V = r →
      (T : V ≃ₛₗ[(((frobeniusEquiv Ω p).symm : Ω ≃+* Ω) : Ω →+* Ω)] V) →
      ∃ e : Basis (Fin r) Ω V, ∀ i : Fin r, T (e i) = e i := by
  let σ : Ω ≃+* Ω := (frobeniusEquiv Ω p).symm
  let σinv : Ω ≃+* Ω := frobeniusEquiv Ω p
  intro r
  induction r with
  | zero =>
    intro V _ _ _ hr T
    exact ⟨Module.finBasisOfFinrankEq Ω V hr, fun i ↦ Fin.elim0 i⟩
  | succ r ih =>
    intro V _ _ _ hr T
    let _ : Nontrivial V := (Module.finrank_pos_iff (R := Ω) (M := V)).mp (by omega)
    obtain ⟨e₀, he₀_ne, he₀_fix⟩ := exists_fixed_nonzero_of_semilinearEquiv p T
    let L : Submodule Ω V := Submodule.span Ω ({e₀} : Set V)
    have hL_inv : ∀ v ∈ L, T v ∈ L ∧ T.symm v ∈ L := fun v hv ↦ by
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hv
      have hsymm : T.symm e₀ = e₀ := by
        conv_lhs => rw [← he₀_fix]
        exact T.symm_apply_apply e₀
      constructor
      · rw [map_smulₛₗ, he₀_fix]
        exact Submodule.smul_mem L (σ a) (Submodule.mem_span_singleton_self e₀)
      · rw [map_smulₛₗ, hsymm]
        exact Submodule.smul_mem L (σinv a) (Submodule.mem_span_singleton_self e₀)
    let Tbar : (V ⧸ L) ≃ₛₗ[(σ : Ω →+* Ω)] (V ⧸ L) :=
      { toFun := Submodule.mapQ L L (T : V →ₛₗ[(σ : Ω →+* Ω)] V) (fun v hv ↦ (hL_inv v hv).1)
        invFun := Submodule.mapQ L L (T.symm : V →ₛₗ[(σinv : Ω →+* Ω)] V)
          (fun v hv ↦ (hL_inv v hv).2)
        left_inv q := by
          obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective L q
          exact congrArg (Submodule.Quotient.mk (p := L)) (T.symm_apply_apply v)
        right_inv q := by
          obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective L q
          exact congrArg (Submodule.Quotient.mk (p := L)) (T.apply_symm_apply v)
        map_add' := map_add _
        map_smul' := map_smulₛₗ _ }
    have hq_finrank : Module.finrank Ω (V ⧸ L) = r := by
      have h := Submodule.finrank_quotient_add_finrank L
      rw [finrank_span_singleton he₀_ne, hr] at h
      omega
    obtain ⟨bbar, hbbar⟩ := ih (V ⧸ L) hq_finrank Tbar
    have hlift (i : Fin r) : ∃ v : V, Submodule.Quotient.mk v = bbar i ∧ T v = v :=
      exists_fixed_lift_of_quotient_fixed p T he₀_fix (fun v hv ↦ (hL_inv v hv).1) (hbbar i)
    let eSucc (i : Fin r) : V := (hlift i).choose
    let e : Fin (r + 1) → V := Fin.cons e₀ eSucc
    have he_li : LinearIndependent Ω e := by
      refine Fintype.linearIndependent_iff.mpr fun g hg ↦ ?_
      have hg' : g 0 • e₀ + ∑ i : Fin r, g i.succ • eSucc i = 0 := by
        rw [Fin.sum_univ_succ] at hg
        exact hg
      have hq : ∑ i : Fin r, g i.succ • bbar i = 0 := by
        have h1 : L.mkQ (g 0 • e₀ + ∑ i : Fin r, g i.succ • eSucc i) = L.mkQ 0 :=
          congrArg L.mkQ hg'
        rw [map_add, map_sum, map_zero, Submodule.mkQ_apply,
          (Submodule.Quotient.mk_eq_zero L).mpr (Submodule.smul_mem L (g 0)
            (Submodule.mem_span_singleton_self e₀)), zero_add] at h1
        simpa [eSucc, Submodule.mkQ_apply, fun i ↦ (hlift i).choose_spec.1] using h1
      have hg_succ : ∀ i : Fin r, g i.succ = 0 :=
        Fintype.linearIndependent_iff.mp bbar.linearIndependent (fun i ↦ g i.succ) hq
      have hg0 : g 0 = 0 := by
        simp only [hg_succ, zero_smul, Finset.sum_const_zero, add_zero] at hg'
        exact (smul_eq_zero.mp hg').resolve_right he₀_ne
      exact Fin.cases hg0 hg_succ
    exact ⟨basisOfLinearIndependentOfCardEqFinrank he_li (by rw [Fintype.card_fin, hr]),
      fun i ↦ by
        rw [coe_basisOfLinearIndependentOfCardEqFinrank]
        exact Fin.cases he₀_fix (fun j ↦ (hlift j).choose_spec.2) i⟩

/-- Fixed points of the inverse Frobenius automorphism on an algebraically closed field of
characteristic $p$ are precisely the prime-field elements $\mathbb{F}_p \hookrightarrow \Omega$. -/
private lemma invFrobenius_eq_self_iff_mem_zmod {Ω : Type*} [Field Ω] [IsAlgClosed Ω]
    (p : ℕ) [Fact p.Prime] [CharP Ω p] (a : Ω) :
    (frobeniusEquiv Ω p).symm a = a ↔ ∃ c : ZMod p, ZMod.castHom (dvd_rfl) Ω c = a := by
  classical
  have hp : p.Prime := Fact.out
  let σ : Ω ≃+* Ω := (frobeniusEquiv Ω p).symm
  let fZMod : ZMod p →+* Ω := ZMod.castHom (dvd_rfl) Ω
  constructor
  · intro ha
    have hap : a ^ p = a := (congrArg σ.symm ha).symm.trans (σ.symm_apply_apply a)
    have hdeg_xp : (Polynomial.X ^ p - Polynomial.X : Polynomial Ω).natDegree = p := by
      rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
      · rw [Polynomial.natDegree_X_pow]
      · rw [Polynomial.natDegree_X_pow, Polynomial.natDegree_X]; exact hp.one_lt
    have hne0 : (Polynomial.X ^ p - Polynomial.X : Polynomial Ω) ≠ 0 :=
      Polynomial.ne_zero_of_natDegree_gt (by rw [hdeg_xp]; exact hp.pos)
    have hroot : a ∈ (Polynomial.X ^ p - Polynomial.X : Polynomial Ω).roots := by
      rw [Polynomial.mem_roots hne0]
      simp [hap]
    let S : Finset Ω := Finset.univ.image fZMod
    have hS_sub : S.val ⊆ (Polynomial.X ^ p - Polynomial.X : Polynomial Ω).roots := by
      intro x hx
      obtain ⟨c, -, rfl⟩ := Finset.mem_image.mp hx
      rw [Polynomial.mem_roots hne0]
      simp [← map_pow, ZMod.pow_card]
    have hS_card : S.card = p := by
      rw [Finset.card_image_of_injective _ fZMod.injective, Finset.card_univ, ZMod.card]
    have heq := Multiset.eq_of_le_of_card_le ((Multiset.le_iff_subset S.nodup).mpr hS_sub)
      (calc
        (Polynomial.X ^ p - Polynomial.X : Polynomial Ω).roots.card
            ≤ (Polynomial.X ^ p - Polynomial.X : Polynomial Ω).natDegree :=
          @Polynomial.card_roots' Ω _ _ (Polynomial.X ^ p - Polynomial.X)
        _ = p := hdeg_xp
        _ = S.card := hS_card.symm)
    rw [← heq] at hroot
    obtain ⟨c, -, hc⟩ := Finset.mem_image.mp hroot
    exact ⟨c, hc⟩
  · rintro ⟨c, rfl⟩
    apply σ.symm.injective
    have hσ_symm_val : σ.symm (fZMod c) = (fZMod c) ^ p := rfl
    rw [RingEquiv.symm_apply_apply, hσ_symm_val, ← map_pow, ZMod.pow_card]

private lemma natCard_fixedPoints_of_semilinearEquiv {Ω V : Type*} [Field Ω] [IsAlgClosed Ω]
    [AddCommGroup V] [Module Ω V] [FiniteDimensional Ω V] (p : ℕ) [Fact p.Prime] [CharP Ω p]
    (T : V ≃ₛₗ[(((frobeniusEquiv Ω p).symm : Ω ≃+* Ω) : Ω →+* Ω)] V) :
    Nat.card {v : V // T v = v} = p ^ Module.finrank Ω V := by
  classical
  let σ : Ω ≃+* Ω := (frobeniusEquiv Ω p).symm
  let fZMod : ZMod p →+* Ω := ZMod.castHom (dvd_rfl) Ω
  obtain ⟨e, he⟩ := exists_fixed_basis_of_semilinearEquiv p (Module.finrank Ω V) V rfl T
  have hfixed_iff := invFrobenius_eq_self_iff_mem_zmod (Ω := Ω) p
  have hcoord_fix (v : {v : V // T v = v}) (i : Fin (Module.finrank Ω V)) :
      σ (e.repr v.1 i) = e.repr v.1 i := by
    have hv := congrArg (fun w ↦ e.repr w i) v.2
    have hTv : T v.1 = ∑ j, σ (e.repr v.1 j) • e j := by
      conv_lhs => rw [← e.sum_repr v.1]; rw [map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_smulₛₗ, he j]
      rfl
    rw [hTv, map_sum, Finset.sum_apply', Finset.sum_eq_single i] at hv
    · simpa using hv
    · intro j _ hji; simp [Basis.repr_self, hji]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  let φ : (Fin (Module.finrank Ω V) → ZMod p) ≃ {v : V // T v = v} :=
    { toFun f := ⟨∑ i, fZMod (f i) • e i, by
        rw [map_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [map_smulₛₗ, he i]
        exact congrArg (· • e i) ((hfixed_iff _).mpr ⟨f i, rfl⟩)⟩
      invFun v i := ((hfixed_iff (e.repr v.1 i)).mp (hcoord_fix v i)).choose
      left_inv f := funext fun i ↦ fZMod.injective <| by
        let v : {v : V // T v = v} := ⟨∑ j, fZMod (f j) • e j, by
          rw [map_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [map_smulₛₗ, he j]
          exact congrArg (· • e j) ((hfixed_iff _).mpr ⟨f j, rfl⟩)⟩
        have hspec : fZMod (((hfixed_iff (e.repr v.1 i)).mp (hcoord_fix v i)).choose) =
            e.repr v.1 i :=
          ((hfixed_iff (e.repr v.1 i)).mp (hcoord_fix v i)).choose_spec
        change fZMod (((hfixed_iff (e.repr v.1 i)).mp (hcoord_fix v i)).choose) = fZMod (f i)
        rw [hspec, e.repr_sum_self]
      right_inv v := Subtype.ext <| by
        conv_rhs => rw [← e.sum_repr v.1]
        refine Finset.sum_congr (s₁ := Finset.univ) rfl fun i _ ↦
          congrArg (· • e i) ((hfixed_iff (e.repr v.1 i)).mp (hcoord_fix v i)).choose_spec }
  rw [Nat.card_congr φ.symm, Nat.card_pi]
  simp

end SemilinearFittingAndLangSteinberg

section MainTheoremAndCorollaries

/-! ### The Hasse–Witt / Cartier rank theorem and corollaries -/

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm
  Algebra.TensorProduct.rightAlgebra Algebra.TensorProduct.right_isScalarTower

private lemma finrank_eq_of_semilinearEquiv_local {k k' V W : Type*} [Field k] [Field k']
    [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k' W]
    {σ : k ≃+* k'} (e : V ≃ₛₗ[(σ : k →+* k')] W) : Module.finrank k V = Module.finrank k' W := by
  have h := lift_rank_eq_of_equiv_equiv σ e.toAddEquiv σ.bijective fun r v ↦ e.map_smulₛₗ r v
  simpa [Module.finrank] using congrArg Cardinal.toNat h

private lemma finrank_range_add_finrank_ker_semilinear_local {k k' V W : Type*} [Field k] [Field k']
    [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k' W] [FiniteDimensional k V]
    {σ : k ≃+* k'} (f : V →ₛₗ[(σ : k →+* k')] W) :
    Module.finrank k' (LinearMap.range f) + Module.finrank k (LinearMap.ker f) =
      Module.finrank k V := by
  let fbar : (V ⧸ LinearMap.ker f) →ₛₗ[(σ : k →+* k')] LinearMap.range f :=
    (LinearMap.ker f).liftQ f.rangeRestrict fun v hv ↦ by simp [LinearMap.mem_ker.mp hv]
  have hbij : Function.Bijective fbar := by
    refine ⟨fun x y hxy ↦ ?_, fun ⟨_, u, hu⟩ ↦ ⟨Submodule.Quotient.mk u, Subtype.ext hu⟩⟩
    obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    rw [Submodule.Quotient.eq, LinearMap.mem_ker, map_sub, sub_eq_zero]
    exact congrArg Subtype.val hxy
  rw [← finrank_eq_of_semilinearEquiv_local (LinearEquiv.ofBijective fbar hbij),
    Submodule.finrank_quotient_add_finrank]

/-- Stabilization of the ascending chain of kernels $\ker(C^r)$ of the regular Cartier iterates
by step $g = \dim_\Omega \Omega_E(0)$. -/
private lemma ker_regularCartierIterate_stabilizes {Ω E : Type*} [Field Ω] [IsAlgClosed Ω]
    [Field E] [Algebra Ω E] (hE : IsFunctionField Ω E) (p : ℕ) [Fact p.Prime] [CharP Ω p] :
    LinearMap.ker (regularCartierIterate (k := Ω) (F := E) p (genus Ω E + genus Ω E)) =
        LinearMap.ker (regularCartierIterate (k := Ω) (F := E) p (genus Ω E)) ∧
      LinearMap.ker (regularCartierIterate (k := Ω) (F := E) p (genus Ω E + 1)) =
        LinearMap.ker (regularCartierIterate (k := Ω) (F := E) p (genus Ω E)) := by
  let W := ↥(weilDifferentialFiltration (0 : Divisor Ω E))
  let _ : FiniteDimensional Ω W := finiteDimensional_weilDifferentialFiltration hE (0 : Divisor Ω E)
  let g : ℕ := genus Ω E
  have hdimW : Module.finrank Ω W = g :=
    finrank_weilDifferentialFiltration_zero hE isIntegrallyClosedIn_of_isAlgClosed
  let C (r : ℕ) := regularCartierIterate (k := Ω) (F := E) p r
  have hker_mono : Monotone fun r ↦ Module.finrank Ω (LinearMap.ker (C r)) := fun r s hrs ↦ by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hrs
    refine Submodule.finrank_mono fun ω hω ↦ ?_
    rw [LinearMap.mem_ker] at hω ⊢
    rw [add_comm, regularCartierIterate_add_apply, hω, map_zero]
  have hker_le (r : ℕ) : Module.finrank Ω (LinearMap.ker (C r)) ≤ g := by
    rw [← hdimW]
    exact Submodule.finrank_le _
  have hstab_exists : ∃ m ≤ g,
      Module.finrank Ω (LinearMap.ker (C m)) = Module.finrank Ω (LinearMap.ker (C (m + 1))) := by
    by_contra hno
    push Not at hno
    have hlt : ∀ m ≤ g, m ≤ Module.finrank Ω (LinearMap.ker (C m)) := fun m ↦ by
      induction m with
      | zero => intro _; exact Nat.zero_le _
      | succ m ih =>
        intro hm
        have h1 := ih (by omega)
        have h2 := hno m (by omega)
        have h3 := hker_mono (Nat.le_succ m)
        dsimp at h3
        omega
    have h4 := hlt g le_rfl
    have h5 := hno g le_rfl
    have h6 := hker_mono (Nat.le_succ g)
    have h7 := hker_le (g + 1)
    dsimp at h6
    omega
  obtain ⟨m, hmg, hm_eq⟩ := hstab_exists
  have hker_m_eq : LinearMap.ker (C m) = LinearMap.ker (C (m + 1)) :=
    Submodule.eq_of_le_of_finrank_eq (fun ω hω ↦ by
      rw [LinearMap.mem_ker] at hω ⊢
      rw [regularCartierIterate_succ_apply, hω, map_zero]) hm_eq
  have hker_stable : ∀ d : ℕ, LinearMap.ker (C (m + d)) = LinearMap.ker (C m) := fun d ↦ by
    induction d with
    | zero => simp
    | succ d ih =>
      refine le_antisymm (fun ω hω ↦ ?_) (fun ω hω ↦ ?_)
      · rw [← ih, LinearMap.mem_ker]
        have h1 : C (m + 1) (C d ω) = 0 := by
          rw [← regularCartierIterate_add_apply, show m + 1 + d = m + (d + 1) by omega]
          exact hω
        have h2 : C d ω ∈ LinearMap.ker (C m) := hker_m_eq.symm ▸ h1
        rw [LinearMap.mem_ker, ← regularCartierIterate_add_apply] at h2
        exact h2
      · have hmem : ω ∈ LinearMap.ker (C (m + d)) := ih.symm ▸ hω
        have h0 : (C (m + d)) ω = 0 := LinearMap.mem_ker.mp hmem
        rw [LinearMap.mem_ker]
        dsimp only [C] at h0 ⊢
        rw [Nat.add_succ, regularCartierIterate_succ_apply, h0, map_zero]
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hmg
  constructor
  · change LinearMap.ker (C (g + g)) = LinearMap.ker (C g)
    rw [show g + g = m + (d + g) by omega, hd, hker_stable, hker_stable]
  · change LinearMap.ker (C (g + 1)) = LinearMap.ker (C g)
    rw [show g + 1 = m + (d + 1) by omega, hd, hker_stable, hker_stable]

private lemma pRank_eq_zero_of_eq_bot {G : Type*} [AddCommGroup G] {H : AddSubgroup G}
    (hbot : H = ⊥) (p : ℕ) : AddCommGroup.pRank H p = 0 := by
  have hsub : Subsingleton (AddSubgroup.torsionBy H (p : ℤ)) := by
    refine ⟨fun a b ↦ Subtype.ext <| Subtype.ext ?_⟩
    have ha : a.1.1 = 0 := by rw [← AddSubgroup.mem_bot, ← hbot]; exact a.1.2
    have hb : b.1.1 = 0 := by rw [← AddSubgroup.mem_bot, ← hbot]; exact b.1.2
    exact ha.trans hb.symm
  rw [AddCommGroup.pRank_def, Nat.card_unique, Nat.factorization_one, Finsupp.zero_apply]

/-- **Hasse–Witt / Cartier rank theorem**: for an algebraic function field $E / \Omega$ over an
algebraically closed field $\Omega$ of prime characteristic $p$, the $p$-rank of $\mathrm{Cl}^0(E)$
equals the stable Cartier rank $\mathrm{rk}(C^g) = \dim_{\Omega} \mathrm{im}(C^g)$ on global
regular differentials $\Omega_E(0) = H^0(C, \Omega^1)$. -/
theorem algClosedPRank_eq_cartierRank {Ω E : Type*} [Field Ω] [IsAlgClosed Ω] [Field E]
    [Algebra Ω E] (hE : IsFunctionField Ω E) (p : ℕ) [Fact p.Prime] [CharP Ω p] :
    algClosedPRank hE p = cartierRank Ω E p (genus Ω E) := by
  have hp : p.Prime := Fact.out
  let W := ↥(weilDifferentialFiltration (0 : Divisor Ω E))
  let _ : FiniteDimensional Ω W := finiteDimensional_weilDifferentialFiltration hE (0 : Divisor Ω E)
  let g : ℕ := genus Ω E
  let C (r : ℕ) := regularCartierIterate (k := Ω) (F := E) p r
  -- Step 1: Fitting stabilization on `W = Ω_E(0)` yields a bijective restriction `T` on `im(C^g)`.
  have hker_g_eq : LinearMap.ker (C (g + g)) = LinearMap.ker (C g) :=
    (ker_regularCartierIterate_stabilizes hE p).1
  have hker_g_succ : LinearMap.ker (C (g + 1)) = LinearMap.ker (C g) :=
    (ker_regularCartierIterate_stabilizes hE p).2
  let V := LinearMap.range (C g)
  have hV_inv : ∀ ω ∈ V, regularCartier p ω ∈ V := by
    rintro _ ⟨η, rfl⟩
    refine ⟨regularCartier p η, ?_⟩
    dsimp only [C]
    rw [← regularCartierIterate_succ_apply, ← regularCartierIterate_one_apply (p := p) η,
      ← regularCartierIterate_add_apply, add_comm, regularCartierIterate_add_apply]
  have hV_surj : ∀ ω ∈ V, ∃ η ∈ V, regularCartier p η = ω := by
    rintro _ ⟨ξ, rfl⟩
    have hker_dim : Module.finrank Ω (LinearMap.ker (C (g + 1))) =
        Module.finrank Ω (LinearMap.ker (C g)) :=
      congrArg (fun S : Submodule Ω W ↦ Module.finrank Ω S) hker_g_succ
    have hrange_dim : Module.finrank Ω (LinearMap.range (C (g + 1))) =
        Module.finrank Ω (LinearMap.range (C g)) := by
      have h1 := finrank_range_add_finrank_ker_semilinear_local (C (g + 1))
      have h2 := finrank_range_add_finrank_ker_semilinear_local (C g)
      rw [hker_dim] at h1
      omega
    have hrange_eq : LinearMap.range (C (g + 1)) = LinearMap.range (C g) :=
      Submodule.eq_of_le_of_finrank_eq (by
        rintro _ ⟨η, rfl⟩
        refine ⟨regularCartier p η, ?_⟩
        dsimp only [C]
        rw [← regularCartierIterate_one_apply (p := p) η, ← regularCartierIterate_add_apply,
          add_comm, regularCartierIterate_add_apply]) hrange_dim
    have hξ : C g ξ ∈ LinearMap.range (C (g + 1)) := by
      rw [hrange_eq]
      exact ⟨ξ, rfl⟩
    obtain ⟨η, hη⟩ := hξ
    exact ⟨C g η, ⟨η, rfl⟩, by rw [← regularCartierIterate_succ_apply, hη]⟩
  have hdisj : Disjoint V (LinearMap.ker (C g)) := by
    rw [Submodule.disjoint_def]
    rintro _ ⟨ξ, rfl⟩ hker
    rw [LinearMap.mem_ker, ← regularCartierIterate_add_apply, ← LinearMap.mem_ker,
      hker_g_eq, LinearMap.mem_ker] at hker
    exact hker
  let Cres : V →ₛₗ[(((frobeniusEquiv Ω p).symm : Ω ≃+* Ω) : Ω →+* Ω)] V :=
    (regularCartier p).restrict hV_inv
  have hCres_bij : Function.Bijective Cres := by
    refine ⟨fun ⟨u, hu⟩ ⟨v, hv⟩ huv ↦ ?_, fun ⟨ω, hω⟩ ↦ ?_⟩
    · have hdiff : regularCartier p (u - v) = 0 := by
        rw [map_sub, sub_eq_zero]
        exact congrArg Subtype.val huv
      have hker : u - v ∈ LinearMap.ker (C g) := by
        rcases eq_or_ne g 0 with hg0 | hg_ne
        · rw [hg0] at hker_g_succ ⊢
          refine hker_g_succ ▸ LinearMap.mem_ker.mpr ?_
          change regularCartierIterate p 1 (u - v) = 0
          rw [regularCartierIterate_one_apply, hdiff]
        · obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero hg_ne
          rw [LinearMap.mem_ker]
          dsimp only [C]
          rw [hd, Nat.succ_eq_add_one, regularCartierIterate_add_apply,
            regularCartierIterate_one_apply, hdiff, map_zero]
      have h0 : u - v ∈ V ⊓ LinearMap.ker (C g) := ⟨Submodule.sub_mem _ hu hv, hker⟩
      rw [hdisj.eq_bot, Submodule.mem_bot, sub_eq_zero] at h0
      exact Subtype.ext h0
    · obtain ⟨η, hη, hCη⟩ := hV_surj ω hω
      exact ⟨⟨η, hη⟩, Subtype.ext hCη⟩
  let T : V ≃ₛₗ[(((frobeniusEquiv Ω p).symm : Ω ≃+* Ω) : Ω →+* Ω)] V :=
    LinearEquiv.ofBijective Cres hCres_bij
  -- Step 2: Match Cartier fixed points with `Cl^0(E)[p]` and count via Lang–Steinberg.
  let incl : {v : V // T v = v} ≃ regularCartierFixedSubgroup (Ω := Ω) (E := E) p :=
    { toFun v := ⟨v.1.1, congrArg Subtype.val v.2⟩
      invFun ω :=
        ⟨⟨ω.1, by
          have hiter : ∀ k : ℕ, C k ω.1 = ω.1 := fun k ↦ by
            induction k with
            | zero => exact regularCartierIterate_zero_apply p ω.1
            | succ k ih => rw [regularCartierIterate_succ_apply, ih]; exact ω.2
          exact ⟨ω.1, hiter g⟩⟩, Subtype.ext ω.2⟩
      left_inv _ := rfl
      right_inv _ := rfl }
  have hcard_fixed :
      Nat.card (regularCartierFixedSubgroup (Ω := Ω) (E := E) p) =
        p ^ cartierRank Ω E p g := by
    rw [← Nat.card_congr incl, natCard_fixedPoints_of_semilinearEquiv p T, cartierRank_def]
  rw [algClosedPRank_def, AddCommGroup.pRank_def,
    Nat.card_congr (torsionByDegreeClassKerEquivCartierFixed hE p).toEquiv,
    hcard_fixed, hp.factorization_pow, Finsupp.single_eq_same]

/-- **Genus upper bound for the $p$-rank over an algebraically closed field**:
$\gamma_p(E / \Omega) \le g(E / \Omega)$. -/
theorem algClosedPRank_le_genus {Ω E : Type*} [Field Ω] [IsAlgClosed Ω] [Field E]
    [Algebra Ω E] (hE : IsFunctionField Ω E) (p : ℕ) [Fact p.Prime] [CharP Ω p] :
    algClosedPRank hE p ≤ genus Ω E := by
  rw [algClosedPRank_eq_cartierRank hE p]
  exact cartierRank_le_genus hE isIntegrallyClosedIn_of_isAlgClosed p (genus Ω E)

/-- **Vanishing of the $p$-rank on rational function fields**: $\gamma_p(\Omega(X) / \Omega) = 0$
for every algebraically closed field $\Omega$ and every $p \in \mathbb{N}$. -/
@[simp, grind =]
theorem algClosedPRank_ratFunc (Ω : Type*) [Field Ω] (p : ℕ) :
    algClosedPRank (IsFunctionField.ratFunc Ω) p = 0 :=
  pRank_eq_zero_of_eq_bot (Divisor.ker_degreeClass_ratFunc_eq_bot Ω) p

/-- **Genus upper bound for the geometric $p$-rank**: for a geometrically reduced function field
$F / k$ with exact constant field $k$ in prime characteristic $p$, the geometric $p$-rank is at most
$g(F / k)$. -/
theorem geometricPRank_le_genus {k F : Type*} [Field k] [Field F] [Algebra k F]
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    [Algebra.IsGeometricallyReduced k F] (p : ℕ) [Fact p.Prime] [CharP k p] :
    geometricPRank hF hex p ≤ genus k F := by
  let Ω := AlgebraicClosure k
  let _ := isDomain_tensorProduct_of_isGeometricallyReduced hex Ω
  let _ : CharP Ω p := charP_of_injective_algebraMap' k p
  let Q := FractionRing (F ⊗[k] Ω)
  have hcomp : constantCompositum F Ω Q = ⊤ := by
    rw [constantCompositum_def]
    exact adjoin_range_right_eq_top_of_isFractionRing_tensorProduct (k := k)
  calc
    geometricPRank hF hex p
        = algClosedPRank (hF.fractionRing_tensorProduct (K := Ω) hex) p :=
            geometricPRank_def hF hex p
    _ ≤ genus Ω Q := algClosedPRank_le_genus (hF.fractionRing_tensorProduct (K := Ω) hex) p
    _ ≤ genus k F := genus_le_genus_of_constantCompositum_eq_top hF hcomp

/-- **Vanishing of the geometric $p$-rank on rational function fields**:
$\gamma_p^{\mathrm{geom}}(k(X) / k) = 0$ for every field $k$ and every $p \in \mathbb{N}$. -/
theorem geometricPRank_ratFunc (k : Type*) [Field k] (p : ℕ) :
    let _ : Algebra.IsGeometricallyReduced k (RatFunc k) :=
      (Algebra.isGeometricallyReduced_field_iff k (RatFunc k)).mpr
        (isReduced_of_injective _
          (Algebra.TensorProduct.comm k (AlgebraicClosure k) (RatFunc k)).injective)
    geometricPRank (IsFunctionField.ratFunc k) isIntegrallyClosedIn_ratFunc p = 0 := by
  dsimp only
  let _ : Algebra.IsGeometricallyReduced k (RatFunc k) :=
    (Algebra.isGeometricallyReduced_field_iff k (RatFunc k)).mpr
      (isReduced_of_injective _
        (Algebra.TensorProduct.comm k (AlgebraicClosure k) (RatFunc k)).injective)
  let Ω := AlgebraicClosure k
  let _ := isDomain_tensorProduct_of_isGeometricallyReduced
    (isIntegrallyClosedIn_ratFunc (k := k)) Ω
  let Q := FractionRing (RatFunc k ⊗[k] Ω)
  let hQ : IsFunctionField Ω Q :=
    (IsFunctionField.ratFunc k).fractionRing_tensorProduct (K := Ω) isIntegrallyClosedIn_ratFunc
  have hcomp : constantCompositum (RatFunc k) Ω Q = ⊤ := by
    rw [constantCompositum_def]
    exact adjoin_range_right_eq_top_of_isFractionRing_tensorProduct (k := k)
  have hgQ : genus Ω Q = 0 := by
    have hle := genus_le_genus_of_constantCompositum_eq_top (IsFunctionField.ratFunc k) hcomp
    rw [genus_ratFunc] at hle
    omega
  have hbot : (Divisor.degreeClass hQ).ker = ⊥ := by
    rw [eq_bot_iff]
    rintro c hc
    obtain ⟨D, rfl⟩ := (Place.orderSystem hQ).divisorClass_surjective c
    rw [AddMonoidHom.mem_ker, Divisor.degreeClass_divisorClass] at hc
    have hdim : 1 ≤ Divisor.dim D := by
      have h := Divisor.degree_add_one_sub_genus_le_dim hQ D
      rw [hc, hgQ] at h
      omega
    obtain ⟨z, hz⟩ :=
      (Divisor.one_le_dim_iff_exists_principal_eq_of_degree_eq_zero hQ hc).mp hdim
    rw [AddSubgroup.mem_bot, Divisor.divisorClass_eq_zero_iff hQ]
    exact ⟨z, hz⟩
  rw [geometricPRank_def, algClosedPRank_def]
  exact pRank_eq_zero_of_eq_bot hbot p

/-- **Isomorphism invariance of the $p$-rank**: a semilinear isomorphism of function fields over
algebraically closed constant fields preserves $\gamma_p$ for every $p \in \mathbb{N}$. -/
theorem algClosedPRank_eq_of_ringEquiv {Ω Ω' E E' : Type*} [Field Ω]
    [Field Ω'] [Field E] [Algebra Ω E] [Field E'] [Algebra Ω' E']
    (hE : IsFunctionField Ω E) (hE' : IsFunctionField Ω' E')
    (σ : Ω ≃+* Ω') (τ : E ≃+* E')
    (h : ∀ c, τ (algebraMap Ω E c) = algebraMap Ω' E' (σ c)) (p : ℕ) :
    algClosedPRank hE' p = algClosedPRank hE p := by
  rw [algClosedPRank_def, algClosedPRank_def]
  exact AddCommGroup.pRank_congr
    (Divisor.degreeZeroClassGroupEquivOfRingEquiv σ τ h hE hE').symm p

end MainTheoremAndCorollaries

section Witnesses

/-! ### Concrete $p$-rank witnesses -/

/-- **Rational witness**: the $3$-rank of $\overline{\mathbb{F}_3}(X)$ is $0$. -/
theorem algClosedPRank_ratFunc_algebraicClosure_zmod_three :
    algClosedPRank (IsFunctionField.ratFunc (AlgebraicClosure (ZMod 3))) 3 = 0 :=
  algClosedPRank_ratFunc (AlgebraicClosure (ZMod 3)) 3

/-- **Supersingular Artin–Schreier witness**: on the genus-$1$ Artin–Schreier curve
$y^3 - y = x^2$ over $\overline{\mathbb{F}_3}$, where $a(E) = 1$, the $3$-rank vanishes. -/
theorem algClosedPRank_artinSchreierMonomial_functionField_three_two :
    let _ : Fact (¬ 3 ∣ 2) := ⟨by decide⟩
    algClosedPRank (ArtinSchreierMonomial.isFunctionField (AlgebraicClosure (ZMod 3)) 3 2) 3 =
      0 := by
  dsimp only
  let _ : Fact (¬ 3 ∣ 2) := ⟨by decide⟩
  let Ω := AlgebraicClosure (ZMod 3)
  let hE := ArtinSchreierMonomial.isFunctionField Ω 3 2
  let _ : CharP Ω 3 := charP_of_injective_algebraMap' (ZMod 3) 3
  have h1 : cartierRank Ω (ArtinSchreierMonomial.FunctionField Ω 3 2) 3 1 = 0 := by
    have ha := aNumber_eq_genus_sub_cartierRank_one hE isIntegrallyClosedIn_of_isAlgClosed 3
    have hle := cartierRank_le_genus hE isIntegrallyClosedIn_of_isAlgClosed 3 1
    rw [ArtinSchreierMonomial.aNumber_functionField_three_two Ω,
      ArtinSchreierMonomial.genus_functionField_three_two Ω] at ha
    rw [ArtinSchreierMonomial.genus_functionField_three_two Ω] at hle
    omega
  rw [algClosedPRank_eq_cartierRank hE 3,
    ArtinSchreierMonomial.genus_functionField_three_two Ω, h1]

end Witnesses

end PaperLib.FunctionField
