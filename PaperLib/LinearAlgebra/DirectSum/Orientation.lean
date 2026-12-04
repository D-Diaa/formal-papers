/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.LinearAlgebra.Reflection
public import TauCeti.LinearAlgebra.Orientation.Exact.Basic

import TauCeti.LinearAlgebra.Determinant.Basic
import TauCeti.LinearAlgebra.Ray
import TauCeti.LinearAlgebra.Reflection

/-!
# Block Involutions, Direct-Sum Orientations, and Module Reflections

This module studies how internal direct-sum decompositions $M = P \oplus Q$, block linear
involutions, and module hyperplane reflections act on orientations over strictly linearly ordered
commutative rings. All results are proved unconditionally under standard Lean axioms.

- **Block involutions** (`PaperLib.Submodule.complInvolution`): over any ring $R$, the $R$-linear
  involution $s_{P, Q} : M \xrightarrow{\sim} M$ fixing $P$ and negating $Q$ for `IsCompl P Q`,
  its determinant $(-1)^{\mathrm{rank}_R(Q)}$ over commutative rings, and its parity law
  $(s_{P, Q})_*(o) = (-1)^n \cdot o$ on arbitrary orientations of $M$.
- **Direct-sum orientations** (`PaperLib.Orientation.ofIsCompl`): the ambient orientation
  $o_P \oplus_{P, Q} o_Q$ induced by orientations of finite free complements $P, Q$, its basis,
  negation, unit-scaling, injectivity, and $(-1)^{mn}$ summand-swap Koszul sign laws, and its
  agreement with `Orientation.ofExact` along $0 \to P \to M \to Q \to 0$ and
  $0 \to P \to M \to M / P \to 0$.
- **Module reflections** (`PaperLib.Orientation.map_reflection`): universal orientation reversal
  $(r_{x, f})_*(o) = -o$ for $f(x) = 2$ on finite free modules, $(-1)^k$ parity for reflection
  words, and a concrete $\mathbb{Z} \times \mathbb{Z}$ sanity check.

## Main definitions

- `PaperLib.Submodule.complInvolution`: block $R$-linear involution across $P$ along a
  complementary submodule $Q$, fixing $P$ and negating $Q$.
- `PaperLib.Orientation.ofIsCompl`: ambient direct-sum orientation on $M$ induced by orientations of
  complementary finite free submodules $P$ and $Q$.

## Main results

- `PaperLib.Submodule.exact_subtype_projectionOnto`: exactness of the complementary-projection
  sequence of a submodule.
- `PaperLib.Submodule.det_complInvolution`: determinant $(-1)^{\mathrm{rank}_R(Q)}$ of
  `PaperLib.Submodule.complInvolution`.
- `PaperLib.Orientation.ofIsCompl_symm`: $(-1)^{mn}$ Koszul swap law for exchanging complementary
  summands.
- `PaperLib.Orientation.ofIsCompl_eq_ofExact_projectionOnto`,
  `PaperLib.Orientation.ofIsCompl_eq_ofExact_mkQ`: compatibility with `Orientation.ofExact` along
  projections and quotients.
- `PaperLib.Orientation.map_complInvolution`,
  `PaperLib.Orientation.map_complInvolution_eq_self_iff_even`,
  `PaperLib.Orientation.map_complInvolution_eq_neg_iff_odd`: block involution orientation parity.
- `PaperLib.Orientation.map_reflection`, `PaperLib.Orientation.map_list_prod_reflection`,
  `PaperLib.Orientation.map_list_prod_reflection_eq_self_iff_even`,
  `PaperLib.Orientation.map_list_prod_reflection_eq_neg_iff_odd`: orientation reversal by
  `Module.reflection` and parity of reflection products.

## References

* [N. Bourbaki, *Algebra. I. Chapters 1–3*][bourbaki1989] (1998), Springer-Verlag, Berlin, Ch. II,
  Section 1; Ch. III, Section 8, ISBN 3-540-64243-9, Zbl 0904.00001.
* [S. Lang, *Algebra*][serge_lang_algebra] (2002), Springer New York, NY, Ch. III, Sections 1–4; Ch.
  XIII, Sections 4–6, doi:10.1007/978-1-4613-0041-0, ISBN 978-0-387-95385-4.

## Tags

direct sum, orientation, complementary submodules, block involution, reflection
-/

public section

open Module

namespace PaperLib

/-! ### 1. Block Involutions Across Complementary Submodules -/

namespace Submodule

section Ring

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]

/-- For complementary submodules $P, Q \le M$, the inclusion `P.subtype` and complementary
projection `Q.projectionOnto P hpq.symm` form an exact pair at $M$. -/
theorem exact_subtype_projectionOnto {P Q : _root_.Submodule R M} (hpq : IsCompl P Q) :
    Function.Exact P.subtype (Q.projectionOnto P hpq.symm) := by
  rw [LinearMap.exact_iff]
  simp

variable {P Q : _root_.Submodule R M} (hpq : IsCompl P Q)

/-- The block $R$-linear involution $s_{P, Q} : M \simeq_R M$ across $P$ along a complementary
submodule $Q$, acting as the identity on $P$ and negation on $Q$. -/
noncomputable def complInvolution : M ≃ₗ[R] M :=
  (_root_.Submodule.prodEquivOfIsCompl P Q hpq).symm.trans
    (((LinearEquiv.refl R P).prodCongr (LinearEquiv.neg R)).trans
      (_root_.Submodule.prodEquivOfIsCompl P Q hpq))

/-- `PaperLib.Submodule.complInvolution` fixes every element of $P$. -/
@[simp, grind =]
theorem complInvolution_apply_mem_left {p : M} (hp : p ∈ P) :
    complInvolution hpq p = p := by
  change _root_.Submodule.prodEquivOfIsCompl P Q hpq
    (((LinearEquiv.refl R P).prodCongr (LinearEquiv.neg R))
      ((_root_.Submodule.prodEquivOfIsCompl P Q hpq).symm (⟨p, hp⟩ : P))) = p
  rw [_root_.Submodule.prodEquivOfIsCompl_symm_apply_left]
  simp

/-- `PaperLib.Submodule.complInvolution` negates every element of $Q$. -/
@[simp, grind =]
theorem complInvolution_apply_mem_right {q : M} (hq : q ∈ Q) :
    complInvolution hpq q = -q := by
  change _root_.Submodule.prodEquivOfIsCompl P Q hpq
    (((LinearEquiv.refl R P).prodCongr (LinearEquiv.neg R))
      ((_root_.Submodule.prodEquivOfIsCompl P Q hpq).symm (⟨q, hq⟩ : Q))) = -q
  rw [_root_.Submodule.prodEquivOfIsCompl_symm_apply_right]
  simp

/-- On $p + q$ with $p \in P$ and $q \in Q$, `PaperLib.Submodule.complInvolution` evaluates to
$p - q$. -/
theorem complInvolution_apply_add {p q : M} (hp : p ∈ P) (hq : q ∈ Q) :
    complInvolution hpq (p + q) = p - q := by
  rw [map_add, complInvolution_apply_mem_left hpq hp, complInvolution_apply_mem_right hpq hq,
    sub_eq_add_neg]

/-- `PaperLib.Submodule.complInvolution` equals the difference of the projections onto $P$ and
$Q$. -/
theorem complInvolution_apply (x : M) :
    complInvolution hpq x = P.projection Q hpq x - Q.projection P hpq.symm x := by
  conv_lhs => rw [← _root_.Submodule.projection_add_projection_eq_self hpq x]
  exact complInvolution_apply_add hpq (_root_.Submodule.projection_apply_mem hpq x)
    (_root_.Submodule.projection_apply_mem hpq.symm x)

/-- `PaperLib.Submodule.complInvolution` is an involution on $M$. -/
theorem complInvolution_involutive : Function.Involutive (complInvolution hpq) := fun x ↦ by
  conv_rhs => rw [← _root_.Submodule.projection_add_projection_eq_self hpq x]
  conv_lhs => rw [← _root_.Submodule.projection_add_projection_eq_self hpq x]
  rw [complInvolution_apply_add hpq (_root_.Submodule.projection_apply_mem hpq x)
      (_root_.Submodule.projection_apply_mem hpq.symm x),
    sub_eq_add_neg,
    complInvolution_apply_add hpq (_root_.Submodule.projection_apply_mem hpq x)
      (neg_mem (_root_.Submodule.projection_apply_mem hpq.symm x)),
    sub_neg_eq_add]

/-- The inverse equivalence of `PaperLib.Submodule.complInvolution` is itself. -/
@[simp, grind =]
theorem complInvolution_symm : (complInvolution hpq).symm = complInvolution hpq := by
  ext x
  rw [LinearEquiv.symm_apply_eq]
  exact (complInvolution_involutive hpq x).symm

/-- Composing `PaperLib.Submodule.complInvolution` with itself yields `LinearEquiv.refl R M`. -/
@[simp, grind =]
theorem complInvolution_trans_self :
    (complInvolution hpq).trans (complInvolution hpq) = LinearEquiv.refl R M := by
  ext x
  exact complInvolution_involutive hpq x

end Ring

section CommRing

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- For finite free complementary submodules $P, Q \le M$ over a commutative ring $R$, the
determinant of `PaperLib.Submodule.complInvolution` is $(-1)^{\mathrm{rank}_R(Q)}$. -/
@[simp]
theorem det_complInvolution {P Q : _root_.Submodule R M} (hpq : IsCompl P Q)
    [Module.Free R P] [Module.Finite R P] [Module.Free R Q] [Module.Finite R Q] :
    LinearEquiv.det (complInvolution hpq) = (-1 : Rˣ) ^ finrank R Q := by
  rw [complInvolution, ← LinearEquiv.trans_assoc, LinearEquiv.det_conj,
    LinearEquiv.det_prodCongr, LinearEquiv.det_refl, one_mul,
    LinearEquiv.det_eq_pow_of_forall_eq_smul (LinearEquiv.neg R) (-1) fun x ↦ by simp]

end CommRing

end Submodule

/-! ### 2. Direct-Sum Orientations of Complementary Submodules and Involution Parity -/

namespace Orientation

section HelperParity

variable {R M ι : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
  [AddCommGroup M] [Module R M]

private lemma neg_one_pow_smul_eq_self_iff_even {o : _root_.Orientation R M ι} {n : ℕ} :
    (-1 : Rˣ) ^ n • o = o ↔ Even n := by
  rcases Nat.even_or_odd n with hn | hn
  · simp [hn, hn.neg_one_pow]
  · simp [Nat.not_even_iff_odd.mpr hn, hn.neg_one_pow, Module.Ray.neg_units_smul,
      (Module.Ray.ne_neg_self o).symm]

private lemma neg_one_pow_smul_eq_neg_iff_odd {o : _root_.Orientation R M ι} {n : ℕ} :
    (-1 : Rˣ) ^ n • o = -o ↔ Odd n := by
  rcases Nat.even_or_odd n with hn | hn
  · simp [Nat.not_odd_iff_even.mpr hn, hn.neg_one_pow, Module.Ray.ne_neg_self o]
  · simp [hn, hn.neg_one_pow, Module.Ray.neg_units_smul]

private lemma injective_of_map_neg {N ι' : Type*} [AddCommGroup N] [Module R N] {m : ℕ}
    [Module.Free R M] [Module.Finite R M] (hm : finrank R M = m)
    {F : _root_.Orientation R M (Fin m) → _root_.Orientation R N ι'} (hF : ∀ o, F (-o) = -F o) :
    Function.Injective F := by
  intro o₁ o₂ h
  let b := finBasisOfFinrankEq R M hm
  rcases b.orientation_eq_or_eq_neg o₁ with rfl | rfl <;>
    rcases b.orientation_eq_or_eq_neg o₂ with rfl | rfl
  · rfl
  · rw [hF] at h
    exact absurd h (Module.Ray.ne_neg_self _)
  · rw [hF] at h
    exact absurd h.symm (Module.Ray.ne_neg_self _)
  · rfl

end HelperParity

section Complement

variable {R M : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
  [AddCommGroup M] [Module R M] {P Q : _root_.Submodule R M} (hpq : IsCompl P Q)
  [Module.Free R P] [Module.Finite R P] [Module.Free R Q] [Module.Finite R Q] {m n : ℕ}

/-- The ambient direct-sum orientation $o_P \oplus_{P, Q} o_Q$ on $M$ induced by orientations
$o_P$ and $o_Q$ of finite free complementary submodules $P$ and $Q$ of ranks $m$ and $n$,
defined by transporting `Orientation.prod oP oQ` along `Submodule.prodEquivOfIsCompl`. -/
noncomputable def ofIsCompl (oP : _root_.Orientation R P (Fin m))
    (oQ : _root_.Orientation R Q (Fin n)) (hm : finrank R P = m) (hn : finrank R Q = n) :
    _root_.Orientation R M (Fin (m + n)) :=
  _root_.Orientation.map (Fin (m + n)) (_root_.Submodule.prodEquivOfIsCompl P Q hpq)
    (_root_.Orientation.prod oP oQ hm hn)

/-- For bases $b_P$ of $P$ and $b_Q$ of $Q$, `PaperLib.Orientation.ofIsCompl` of their
orientations equals the orientation of the basis of $M$ listing $b_P$ followed by $b_Q$. -/
@[simp]
theorem ofIsCompl_basis_orientation (bP : Basis (Fin m) R P) (bQ : Basis (Fin n) R Q)
    (hm : finrank R P = m) (hn : finrank R Q = n) :
    ofIsCompl hpq bP.orientation bQ.orientation hm hn =
      (((bP.prod bQ).reindex finSumFinEquiv).map
        (_root_.Submodule.prodEquivOfIsCompl P Q hpq)).orientation := by
  rw [ofIsCompl, _root_.Orientation.prod_basis_orientation, Basis.orientation_map]

/-- Negating the orientation of $P$ negates `PaperLib.Orientation.ofIsCompl`. -/
@[simp, grind =]
theorem ofIsCompl_neg_left (oP : _root_.Orientation R P (Fin m))
    (oQ : _root_.Orientation R Q (Fin n)) (hm : finrank R P = m) (hn : finrank R Q = n) :
    ofIsCompl hpq (-oP) oQ hm hn = -ofIsCompl hpq oP oQ hm hn := by
  rw [ofIsCompl, _root_.Orientation.prod_neg_left, _root_.Orientation.map_neg]
  rfl

/-- Negating the orientation of $Q$ negates `PaperLib.Orientation.ofIsCompl`. -/
@[simp, grind =]
theorem ofIsCompl_neg_right (oP : _root_.Orientation R P (Fin m))
    (oQ : _root_.Orientation R Q (Fin n)) (hm : finrank R P = m) (hn : finrank R Q = n) :
    ofIsCompl hpq oP (-oQ) hm hn = -ofIsCompl hpq oP oQ hm hn := by
  rw [ofIsCompl, _root_.Orientation.prod_neg_right, _root_.Orientation.map_neg]
  rfl

/-- Reversing both summand orientations simultaneously preserves `PaperLib.Orientation.ofIsCompl`.
-/
theorem ofIsCompl_neg_neg (oP : _root_.Orientation R P (Fin m))
    (oQ : _root_.Orientation R Q (Fin n)) (hm : finrank R P = m) (hn : finrank R Q = n) :
    ofIsCompl hpq (-oP) (-oQ) hm hn = ofIsCompl hpq oP oQ hm hn := by
  rw [ofIsCompl_neg_left, ofIsCompl_neg_right, Module.Ray.neg_neg]

/-- Scaling the first summand orientation by a unit $u \in R^\times$ scales
`PaperLib.Orientation.ofIsCompl` by $u$. -/
@[simp, grind =]
theorem ofIsCompl_units_smul_left (u : Rˣ) (oP : _root_.Orientation R P (Fin m))
    (oQ : _root_.Orientation R Q (Fin n)) (hm : finrank R P = m) (hn : finrank R Q = n) :
    ofIsCompl hpq (u • oP) oQ hm hn = u • ofIsCompl hpq oP oQ hm hn :=
  Module.Ray.units_smul_of_map_neg (F := fun o ↦ ofIsCompl hpq o oQ hm hn)
    (fun o ↦ ofIsCompl_neg_left hpq o oQ hm hn) u oP

/-- Scaling the second summand orientation by a unit $u \in R^\times$ scales
`PaperLib.Orientation.ofIsCompl` by $u$. -/
@[simp, grind =]
theorem ofIsCompl_units_smul_right (u : Rˣ) (oP : _root_.Orientation R P (Fin m))
    (oQ : _root_.Orientation R Q (Fin n)) (hm : finrank R P = m) (hn : finrank R Q = n) :
    ofIsCompl hpq oP (u • oQ) hm hn = u • ofIsCompl hpq oP oQ hm hn :=
  Module.Ray.units_smul_of_map_neg (F := fun o ↦ ofIsCompl hpq oP o hm hn)
    (fun o ↦ ofIsCompl_neg_right hpq oP o hm hn) u oQ

/-- `PaperLib.Orientation.ofIsCompl` is injective in the orientation of the first summand $P$. -/
theorem ofIsCompl_left_injective (oQ : _root_.Orientation R Q (Fin n))
    (hm : finrank R P = m) (hn : finrank R Q = n) :
    Function.Injective fun oP : _root_.Orientation R P (Fin m) ↦ ofIsCompl hpq oP oQ hm hn :=
  injective_of_map_neg hm fun o ↦ ofIsCompl_neg_left hpq o oQ hm hn

/-- `PaperLib.Orientation.ofIsCompl` is injective in the orientation of the second summand $Q$. -/
theorem ofIsCompl_right_injective (oP : _root_.Orientation R P (Fin m))
    (hm : finrank R P = m) (hn : finrank R Q = n) :
    Function.Injective fun oQ : _root_.Orientation R Q (Fin n) ↦ ofIsCompl hpq oP oQ hm hn :=
  injective_of_map_neg hn fun o ↦ ofIsCompl_neg_right hpq oP o hm hn

/-- Injectivity equivalence for the first argument of `PaperLib.Orientation.ofIsCompl`. -/
@[simp, grind =]
theorem ofIsCompl_inj_left {oP oP' : _root_.Orientation R P (Fin m)}
    (oQ : _root_.Orientation R Q (Fin n)) (hm : finrank R P = m) (hn : finrank R Q = n) :
    ofIsCompl hpq oP oQ hm hn = ofIsCompl hpq oP' oQ hm hn ↔ oP = oP' :=
  (ofIsCompl_left_injective hpq oQ hm hn).eq_iff

/-- Injectivity equivalence for the second argument of `PaperLib.Orientation.ofIsCompl`. -/
@[simp, grind =]
theorem ofIsCompl_inj_right (oP : _root_.Orientation R P (Fin m))
    {oQ oQ' : _root_.Orientation R Q (Fin n)} (hm : finrank R P = m) (hn : finrank R Q = n) :
    ofIsCompl hpq oP oQ hm hn = ofIsCompl hpq oP oQ' hm hn ↔ oQ = oQ' :=
  (ofIsCompl_right_injective hpq oP hm hn).eq_iff

/-- Exchanging the order of two complementary finite free submodules $P$ and $Q$ of ranks $m$ and
$n$ multiplies their induced direct-sum orientation on $M$ by the Koszul sign $(-1)^{mn}$. -/
theorem ofIsCompl_symm (oP : _root_.Orientation R P (Fin m))
    (oQ : _root_.Orientation R Q (Fin n)) (hm : finrank R P = m) (hn : finrank R Q = n) :
    ofIsCompl hpq.symm oQ oP hn hm =
      (-1 : Rˣ) ^ (m * n) •
        _root_.Orientation.reindex R M (finCongr (add_comm m n))
          (ofIsCompl hpq oP oQ hm hn) := by
  have hcomm :
      _root_.Orientation.map (Fin (m + n)) (_root_.Submodule.prodEquivOfIsCompl Q P hpq.symm)
          (_root_.Orientation.map (Fin (m + n)) (LinearEquiv.prodComm R P Q)
            (_root_.Orientation.prod oP oQ hm hn)) =
        ofIsCompl hpq oP oQ hm hn := by
    rw [← _root_.Orientation.map_trans]
    have heq :
        (LinearEquiv.prodComm R P Q).trans (_root_.Submodule.prodEquivOfIsCompl Q P hpq.symm) =
          _root_.Submodule.prodEquivOfIsCompl P Q hpq := by
      ext ⟨p, q⟩
      exact add_comm (q : M) (p : M)
    rw [heq]
    rfl
  rw [_root_.Orientation.map_prodComm_prod, _root_.Orientation.map_units_smul,
    _root_.Orientation.map_reindex] at hcomm
  change (-1 : Rˣ) ^ (m * n) •
      _root_.Orientation.reindex R M (finCongr (add_comm n m))
        (ofIsCompl hpq.symm oQ oP hn hm) =
    ofIsCompl hpq oP oQ hm hn at hcomm
  have hre : (finCongr (add_comm n m)).trans (finCongr (add_comm m n)) = Equiv.refl _ := by
    ext
    rfl
  rw [← hcomm, _root_.Orientation.reindex_units_smul, ← _root_.Orientation.reindex_trans, hre,
    _root_.Orientation.reindex_refl, Equiv.refl_apply, ← mul_smul, ← pow_add, ← two_mul,
    pow_mul, neg_one_sq, one_pow, one_smul]

/-- When $mn$ is even, exchanging $P$ and $Q$ preserves `PaperLib.Orientation.ofIsCompl` up to
canonical index identification. -/
theorem ofIsCompl_symm_of_even (oP : _root_.Orientation R P (Fin m))
    (oQ : _root_.Orientation R Q (Fin n)) (hm : finrank R P = m) (hn : finrank R Q = n)
    (heven : Even (m * n)) :
    ofIsCompl hpq.symm oQ oP hn hm =
      _root_.Orientation.reindex R M (finCongr (add_comm m n))
        (ofIsCompl hpq oP oQ hm hn) := by
  rw [ofIsCompl_symm, heven.neg_one_pow, one_smul]

/-- Along the split short exact sequence $0 \to P \to M \to Q \to 0$ given by `P.subtype` and
`Q.projectionOnto P hpq.symm`, `PaperLib.Orientation.ofIsCompl` agrees with
`Orientation.ofExact`. -/
theorem ofIsCompl_eq_ofExact_projectionOnto (oP : _root_.Orientation R P (Fin m))
    (oQ : _root_.Orientation R Q (Fin n)) (hm : finrank R P = m) (hn : finrank R Q = n) :
    ofIsCompl hpq oP oQ hm hn =
      _root_.Orientation.ofExact (_root_.Submodule.injective_subtype P)
        (PaperLib.Submodule.exact_subtype_projectionOnto hpq)
        (_root_.Submodule.projectionOnto_surjective hpq.symm) oP oQ hm hn := by
  rw [ofIsCompl, ← _root_.Orientation.ofExact_inl_snd oP oQ hm hn]
  have hmap := _root_.Orientation.map_ofExact
    (LinearMap.inl_injective (R := R) (M := P) (M₂ := Q))
    Function.Exact.inl_snd LinearMap.snd_surjective
    (_root_.Submodule.injective_subtype P) (PaperLib.Submodule.exact_subtype_projectionOnto hpq)
    (_root_.Submodule.projectionOnto_surjective hpq.symm)
    (LinearEquiv.refl R P) (_root_.Submodule.prodEquivOfIsCompl P Q hpq) (LinearEquiv.refl R Q)
    (fun x ↦ by simp) (fun y ↦ by simp) oP oQ hm hn
  simpa using hmap

/-- Along the quotient short exact sequence $0 \to P \to M \to M / P \to 0$,
`PaperLib.Orientation.ofIsCompl` agrees with `Orientation.ofExact` after transporting $o_Q$ along
the inverse of `Submodule.quotientEquivOfIsCompl`. -/
theorem ofIsCompl_eq_ofExact_mkQ (oP : _root_.Orientation R P (Fin m))
    (oQ : _root_.Orientation R Q (Fin n)) (hm : finrank R P = m) (hn : finrank R Q = n) :
    let : Module.Free R (M ⧸ P) :=
      Module.Free.of_equiv (_root_.Submodule.quotientEquivOfIsCompl P Q hpq).symm
    let : Module.Finite R (M ⧸ P) :=
      Module.Finite.equiv (_root_.Submodule.quotientEquivOfIsCompl P Q hpq).symm
    ofIsCompl hpq oP oQ hm hn =
      _root_.Orientation.ofExact (_root_.Submodule.injective_subtype P)
        (LinearMap.exact_subtype_mkQ P) P.mkQ_surjective oP
        (_root_.Orientation.map (Fin n)
          (_root_.Submodule.quotientEquivOfIsCompl P Q hpq).symm oQ) hm
        ((_root_.Submodule.quotientEquivOfIsCompl P Q hpq).finrank_eq.trans hn) := by
  intro _ _
  rw [ofIsCompl_eq_ofExact_projectionOnto hpq oP oQ hm hn]
  have hmap := _root_.Orientation.map_ofExact
    (_root_.Submodule.injective_subtype P) (PaperLib.Submodule.exact_subtype_projectionOnto hpq)
    (_root_.Submodule.projectionOnto_surjective hpq.symm)
    (_root_.Submodule.injective_subtype P) (LinearMap.exact_subtype_mkQ P) P.mkQ_surjective
    (LinearEquiv.refl R P) (LinearEquiv.refl R M)
    (_root_.Submodule.quotientEquivOfIsCompl P Q hpq).symm
    (fun _ ↦ rfl)
    (fun y ↦ by
      rw [LinearEquiv.refl_apply, ← _root_.Submodule.quotientEquivOfIsCompl_apply_mk hpq y,
        LinearEquiv.symm_apply_apply]
      rfl)
    oP oQ hm hn
  simpa using hmap

/-- Transporting any $\iota$-indexed orientation $o$ of $M$ along
`PaperLib.Submodule.complInvolution hpq` multiplies $o$ by $(-1)^n$, where
$m = \mathrm{rank}_R(P)$, $n = \mathrm{rank}_R(Q)$, and $|\iota| = m + n$. -/
theorem map_complInvolution {ι : Type*} [Fintype ι] (hm : finrank R P = m) (hn : finrank R Q = n)
    (hι : Fintype.card ι = m + n) (o : _root_.Orientation R M ι) :
    _root_.Orientation.map ι (PaperLib.Submodule.complInvolution hpq) o = (-1 : Rˣ) ^ n • o := by
  let bM : Basis ι R M :=
    ((((finBasisOfFinrankEq R P hm).prod (finBasisOfFinrankEq R Q hn)).reindex finSumFinEquiv).map
      (_root_.Submodule.prodEquivOfIsCompl P Q hpq)).reindex (Fintype.equivFinOfCardEq hι).symm
  rw [bM.map_orientation_eq_det_inv_smul, PaperLib.Submodule.det_complInvolution, hn, ← inv_pow,
    inv_neg, inv_one]

/-- `PaperLib.Submodule.complInvolution hpq` preserves an orientation $o$ of $M$ (with
$|\iota| = m + n$) if and only if $n = \mathrm{rank}_R(Q)$ is even. -/
theorem map_complInvolution_eq_self_iff_even {ι : Type*} [Fintype ι]
    (hm : finrank R P = m) (hn : finrank R Q = n) (hι : Fintype.card ι = m + n)
    (o : _root_.Orientation R M ι) :
    _root_.Orientation.map ι (PaperLib.Submodule.complInvolution hpq) o = o ↔ Even n := by
  rw [map_complInvolution hpq hm hn hι o, neg_one_pow_smul_eq_self_iff_even]

/-- `PaperLib.Submodule.complInvolution hpq` reverses an orientation $o$ of $M$ (with
$|\iota| = m + n$) if and only if $n = \mathrm{rank}_R(Q)$ is odd. -/
theorem map_complInvolution_eq_neg_iff_odd {ι : Type*} [Fintype ι]
    (hm : finrank R P = m) (hn : finrank R Q = n) (hι : Fintype.card ι = m + n)
    (o : _root_.Orientation R M ι) :
    _root_.Orientation.map ι (PaperLib.Submodule.complInvolution hpq) o = -o ↔ Odd n := by
  rw [map_complInvolution hpq hm hn hι o, neg_one_pow_smul_eq_neg_iff_odd]

end Complement

/-! ### 3. Universal Orientation Reversal by Module Reflections -/

section Reflection

variable {R M ι : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
  [AddCommGroup M] [Module R M] [Module.Free R M] [Module.Finite R M]

/-- Every module reflection `Module.reflection h` ($f(x) = 2$) on a finite free $R$-module $M$
reverses every orientation $o$ of $M$ indexed by a finite set $\iota$ admitting an $\iota$-indexed
basis of $M$. -/
theorem map_reflection [Finite ι] (hb : Nonempty (Basis ι R M)) {x : M} {f : Dual R M}
    (h : f x = 2) (o : _root_.Orientation R M ι) :
    _root_.Orientation.map ι (Module.reflection h) o = -o := by
  obtain ⟨b⟩ := hb
  rw [b.map_orientation_eq_det_inv_smul, Module.det_reflection, inv_neg, inv_one,
    Module.Ray.neg_units_smul, one_smul]

/-- Transporting an orientation $o$ of $M$ along the composite of a finite list of module
reflections multiplies $o$ by $(-1)^k$, where $k$ is the length of the list. -/
theorem map_list_prod_reflection [Finite ι] (hb : Nonempty (Basis ι R M))
    (l : List { p : M × Dual R M // p.2 p.1 = 2 }) (o : _root_.Orientation R M ι) :
    _root_.Orientation.map ι (l.map fun p ↦ Module.reflection p.2).prod o =
      (-1 : Rˣ) ^ l.length • o := by
  induction l with
  | nil =>
    simp only [List.map_nil, List.prod_nil, List.length_nil, pow_zero, one_smul]
    change _root_.Orientation.map ι (LinearEquiv.refl R M) o = o
    simp
  | cons p l ih =>
    rw [List.map_cons, List.prod_cons, List.length_cons, pow_succ']
    have hmul :
        Module.reflection p.2 * (l.map fun q ↦ Module.reflection q.2).prod =
          ((l.map fun q ↦ Module.reflection q.2).prod).trans (Module.reflection p.2) :=
      rfl
    rw [hmul, _root_.Orientation.map_trans, ih, _root_.Orientation.map_units_smul,
      map_reflection hb p.2, mul_smul, Module.Ray.neg_units_smul, one_smul,
      Module.Ray.units_smul_neg]

/-- A product of $k$ module reflections preserves $o$ if and only if $k$ is even. -/
theorem map_list_prod_reflection_eq_self_iff_even [Finite ι] (hb : Nonempty (Basis ι R M))
    (l : List { p : M × Dual R M // p.2 p.1 = 2 }) (o : _root_.Orientation R M ι) :
    _root_.Orientation.map ι (l.map fun p ↦ Module.reflection p.2).prod o = o ↔ Even l.length := by
  rw [map_list_prod_reflection hb l o, neg_one_pow_smul_eq_self_iff_even]

/-- A product of $k$ module reflections reverses $o$ if and only if $k$ is odd. -/
theorem map_list_prod_reflection_eq_neg_iff_odd [Finite ι] (hb : Nonempty (Basis ι R M))
    (l : List { p : M × Dual R M // p.2 p.1 = 2 }) (o : _root_.Orientation R M ι) :
    _root_.Orientation.map ι (l.map fun p ↦ Module.reflection p.2).prod o = -o ↔ Odd l.length := by
  rw [map_list_prod_reflection hb l o, neg_one_pow_smul_eq_neg_iff_odd]

end Reflection

end Orientation

section IntReflectionWitness

private def intReflVec : ℤ × ℤ := (1, 0)

private def intReflDual : Dual ℤ (ℤ × ℤ) := (2 : ℤ) • LinearMap.fst ℤ ℤ ℤ

private lemma intReflDual_self : intReflDual intReflVec = 2 := by
  simp [intReflDual, intReflVec]

-- Sanity check: evaluating `Module.reflection` and its orientation action on `ℤ × ℤ`.
example (y : ℤ × ℤ) :
    _root_.Module.reflection intReflDual_self y = (-y.1, y.2) := by
  ext
  · simp only [_root_.Module.reflection_apply, intReflDual, intReflVec, LinearMap.smul_apply,
      LinearMap.fst_apply, smul_eq_mul, Prod.fst_sub, Prod.smul_fst, mul_one]
    ring
  · simp [_root_.Module.reflection_apply, intReflDual, intReflVec]

example :
    _root_.Orientation.map (Fin 2) (_root_.Module.reflection intReflDual_self)
        (Basis.finTwoProd ℤ).orientation =
      -(Basis.finTwoProd ℤ).orientation :=
  Orientation.map_reflection ⟨Basis.finTwoProd ℤ⟩ intReflDual_self
    (Basis.finTwoProd ℤ).orientation

example :
    _root_.Orientation.map (Fin 2)
        ((_root_.Module.reflection intReflDual_self).trans
          (_root_.Module.reflection intReflDual_self))
        (Basis.finTwoProd ℤ).orientation =
      (Basis.finTwoProd ℤ).orientation := by
  rw [_root_.Orientation.map_trans,
    Orientation.map_reflection ⟨Basis.finTwoProd ℤ⟩ intReflDual_self,
    Orientation.map_reflection ⟨Basis.finTwoProd ℤ⟩ intReflDual_self,
    _root_.Module.Ray.neg_neg]

end IntReflectionWitness

end PaperLib
