/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Group.Finsupp
public import Mathlib.GroupTheory.Finiteness

import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.GroupTheory.Congruence.Basic
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.PrincipalIdealDomain

/-!
# Rédei's Theorem, Markov Reachability Congruences, and Finite Markov Bases

This module proves Rédei's theorem that every additive congruence on a finitely generated
commutative monoid is finitely generated, characterizes generated additive congruences via chains
of elementary Markov steps, and establishes the existence of finite Markov bases for lattice
congruences $\equiv_H$ ($H \le (\iota \to \mathbb{Z})$) together with the structure of the
associated cancellative quotient monoids $P_H \le (\iota \to \mathbb{Z}) \mathbin{/} H$.
All results are proved unconditionally under standard Lean axioms.

## Main definitions

* `PaperLib.AddCon.mapAddEquiv`: transport of an additive congruence along an additive
  equivalence.
* `PaperLib.AddCon.IsMarkovStep`, `PaperLib.AddCon.IsMarkovReachable`,
  `PaperLib.AddCon.markovAddCon`: elementary Markov moves, Markov chain reachability, and the
  induced additive congruence.
* `PaperLib.AddSubgroup.natCastPi`, `PaperLib.AddSubgroup.latticeAddCon`,
  `PaperLib.AddSubgroup.markovBasis`: coordinatewise inclusion
  $(\iota \to \mathbb{N}) \to+ (\iota \to \mathbb{Z})$, lattice congruence $\equiv_H$, and a
  chosen finite Markov basis when $\iota$ is finite.
* `PaperLib.AddSubgroup.quotientMonoidHom`, `PaperLib.AddSubgroup.quotientMonoid`,
  `PaperLib.AddSubgroup.quotientMonoidEquiv`: canonical quotient homomorphism, image quotient
  submonoid $P_H \le (\iota \to \mathbb{Z}) \mathbin{/} H$, and isomorphism
  $((\iota \to \mathbb{N}) \mathbin{/} {\equiv_H}) \simeq_+ P_H$.

## Main results

* `PaperLib.AddCon.exists_finset_addConGen_eq`, `PaperLib.AddCon.exists_finset_addConGen_eq_pi`,
  `PaperLib.AddCon.exists_finset_addConGen_eq_of_fg`: Rédei's theorem for additive congruences on
  $\sigma \to_0 \mathbb{N}$, $\iota \to \mathbb{N}$, and any finitely generated additive commutative
  monoid.
* `PaperLib.AddCon.markovAddCon_eq_addConGen`, `PaperLib.AddCon.addConGen_iff_isMarkovReachable`,
  `PaperLib.AddCon.isMarkovReachable_iff_exists_chain`: identification of generated additive
  congruences with finite Markov chains.
* `PaperLib.AddSubgroup.exists_markov_basis`, `PaperLib.AddSubgroup.sub_mem_of_mem_markovBasis`,
  `PaperLib.AddSubgroup.addConGen_markovBasis`,
  `PaperLib.AddSubgroup.sub_mem_iff_exists_markov_chain`,
  `PaperLib.AddSubgroup.sub_mem_iff_isMarkovReachable`: existence and characterization of finite
  Markov bases for lattice congruences $\equiv_H$ when $\iota$ is finite.
* `PaperLib.AddSubgroup.isCancelAdd_quotientMonoid`, `PaperLib.AddSubgroup.quotientMonoid_fg`:
  cancellativity and finite generation of $P_H$.

## References

* [M. F. Atiyah and I. G. Macdonald, *Introduction to commutative algebra*][atiyah-macdonald]
  (1969), Addison-Wesley Publishing Co., Reading, Mass.-London-Don Mills, Ont, Chapter 7, MR242802.
* [D. Eisenbud, *Commutative algebra*][Eisenbud1995] (1995), Graduate Texts in Mathematics, Chapter
  1 (Hilbert's Basis Theorem), doi:10.1007/978-1-4612-5350-1, ISBN 978-0-387-94268-1.
* [S. Lang, *Algebra*][serge_lang_algebra] (2002), Graduate Texts in Mathematics, Ch. I, Sections
  1–5; Ch. IV, Section 4, doi:10.1007/978-1-4613-0041-0, ISBN 978-0-387-95385-4.

## Tags

Rédei's theorem, additive congruence, Markov basis, lattice congruence, commutative monoid
-/

public section

namespace PaperLib

section RedeiTheorem

namespace AddCon

open _root_.AddCon (addConGen_le)

/-- Transport an additive congruence on `M` along an additive equivalence `e : M ≃+ N`. -/
def mapAddEquiv {M N : Type*} [Add M] [Add N] (e : M ≃+ N) (c : AddCon M) : AddCon N :=
  c.comap e.symm e.symm.map_add

/-- Two elements `x, y : N` are related by `mapAddEquiv e c` if and only if `e.symm x` and
`e.symm y` are related by `c`. -/
@[simp, grind =]
lemma mapAddEquiv_rel {M N : Type*} [Add M] [Add N] (e : M ≃+ N) (c : AddCon M) (x y : N) :
    mapAddEquiv e c x y ↔ c (e.symm x) (e.symm y) := by
  rfl

/-- Applying a transported additive congruence at `e x` and `e y` reduces to `c x y`. -/
lemma mapAddEquiv_apply {M N : Type*} [Add M] [Add N] (e : M ≃+ N) (c : AddCon M) (x y : M) :
    mapAddEquiv e c (e x) (e y) ↔ c x y := by
  simp only [mapAddEquiv_rel, AddEquiv.symm_apply_apply]

/-- Transporting an additive congruence along the identity equivalence leaves it unchanged. -/
@[simp, grind =]
lemma mapAddEquiv_refl {M : Type*} [Add M] (c : AddCon M) :
    mapAddEquiv (AddEquiv.refl M) c = c := by
  ext x y
  rfl

/-- Transporting an additive congruence along a composite additive equivalence equals transporting
sequentially along each equivalence. -/
lemma mapAddEquiv_trans {M N P : Type*} [Add M] [Add N] [Add P]
    (e₁ : M ≃+ N) (e₂ : N ≃+ P) (c : AddCon M) :
    mapAddEquiv (e₁.trans e₂) c = mapAddEquiv e₂ (mapAddEquiv e₁ c) := by
  ext x y
  rfl

/-- Transporting along `e` followed by `e.symm` recovers the original additive congruence. -/
@[simp, grind =]
lemma mapAddEquiv_symm_mapAddEquiv {M N : Type*} [Add M] [Add N] (e : M ≃+ N) (c : AddCon M) :
    mapAddEquiv e.symm (mapAddEquiv e c) = c := by
  ext x y
  simp only [mapAddEquiv_rel, AddEquiv.symm_symm, AddEquiv.symm_apply_apply]

/-- Transporting along `e.symm` followed by `e` recovers the original additive congruence. -/
@[simp, grind =]
lemma mapAddEquiv_mapAddEquiv_symm {M N : Type*} [Add M] [Add N] (e : M ≃+ N) (c : AddCon N) :
    mapAddEquiv e (mapAddEquiv e.symm c) = c := by
  ext x y
  simp only [mapAddEquiv_rel, AddEquiv.symm_symm, AddEquiv.apply_symm_apply]

/-- Transporting additive congruences along an additive equivalence is monotone. -/
@[gcongr]
lemma mapAddEquiv_mono {M N : Type*} [Add M] [Add N] {e : M ≃+ N} {c₁ c₂ : AddCon M}
    (h : c₁ ≤ c₂) : mapAddEquiv e c₁ ≤ mapAddEquiv e c₂ :=
  fun _ _ hxy ↦ h hxy

/-- Transporting a generated additive congruence along `e : M ≃+ N` yields the additive congruence
generated by the transported relation. -/
lemma mapAddEquiv_addConGen {M N : Type*} [Add M] [Add N] (e : M ≃+ N) (r : M → M → Prop) :
    mapAddEquiv e (addConGen r) = addConGen (fun x y ↦ r (e.symm x) (e.symm y)) := by
  exact _root_.AddCon.comap_addConGen_equiv e.symm r

/-- **Rédei's theorem** on free finitely supported commutative monoids: every additive congruence
`c` on `σ →₀ ℕ` (`σ` finite) is finitely generated. -/
theorem exists_finset_addConGen_eq {σ : Type*} [Finite σ] (c : AddCon (σ →₀ ℕ)) :
    ∃ F : Finset ((σ →₀ ℕ) × (σ →₀ ℕ)), addConGen (fun a b ↦ (a, b) ∈ F) = c := by
  classical
  -- Step 1: Realize `ℤ[σ →₀ ℕ]` as a Noetherian polynomial ring and finitely generate the
  -- binomial ideal associated to `c`.
  let R := AddMonoidAlgebra ℤ (σ →₀ ℕ)
  have : IsNoetherianRing R := MvPolynomial.isNoetherianRing
  let f : (σ →₀ ℕ) × (σ →₀ ℕ) → R := fun p ↦
    AddMonoidAlgebra.single p.1 (1 : ℤ) - AddMonoidAlgebra.single p.2 (1 : ℤ)
  let I : Ideal R := Ideal.span (f '' {p | c p.1 p.2})
  obtain ⟨s', hs'_sub, hs'_eq⟩ :=
    (Submodule.fg_span_iff_fg_span_finset_subset (f '' {p | c p.1 p.2})).mp
      (IsNoetherian.noetherian I)
  -- Step 2: Lift the finite generating set `s'` to a finite relation `F ⊆ c`.
  choose g hg_c hg_eq using fun x : s' ↦ hs'_sub x.2
  let F : Finset ((σ →₀ ℕ) × (σ →₀ ℕ)) := s'.attach.image g
  refine ⟨F, le_antisymm ?_ ?_⟩
  · rw [addConGen_le]
    intro a b hab
    rcases Finset.mem_image.mp hab with ⟨x, _, hgx⟩
    have hc := hg_c x
    rwa [hgx] at hc
  -- Step 3: Show `c ≤ c'` via the quotient monoid-algebra homomorphism `ℤ[σ →₀ ℕ] →+* ℤ[M / c']`.
  · let c' := addConGen (fun a b ↦ (a, b) ∈ F)
    intro a b hab
    let φ : R →+* AddMonoidAlgebra ℤ c'.Quotient := AddMonoidAlgebra.mapDomainRingHom ℤ c'.mk'
    have h_ker : I ≤ RingHom.ker φ := by
      rw [show I = Ideal.span ↑s' from hs'_eq, Ideal.span_le]
      intro y hy
      have hy_eq : f (g ⟨y, hy⟩) = y := hg_eq ⟨y, hy⟩
      rw [← hy_eq, SetLike.mem_coe, RingHom.mem_ker, map_sub]
      dsimp only [φ, f]
      rw [AddMonoidAlgebra.mapDomainRingHom_apply, AddMonoidAlgebra.mapDomainRingHom_apply,
        AddMonoidAlgebra.mapDomain_single, AddMonoidAlgebra.mapDomain_single]
      have hp_mem : g ⟨y, hy⟩ ∈ F := Finset.mem_image.mpr ⟨⟨y, hy⟩, Finset.mem_attach _ _, rfl⟩
      have h_rel : c'.mk' (g ⟨y, hy⟩).1 = c'.mk' (g ⟨y, hy⟩).2 :=
        (_root_.AddCon.eq c').mpr (AddConGen.Rel.of _ _ hp_mem)
      rw [h_rel, sub_self]
    have h_zero : φ (f (a, b)) = 0 := h_ker (Ideal.subset_span ⟨(a, b), hab, rfl⟩)
    dsimp only [φ, f] at h_zero
    rw [map_sub, AddMonoidAlgebra.mapDomainRingHom_apply,
      AddMonoidAlgebra.mapDomainRingHom_apply, AddMonoidAlgebra.mapDomain_single,
      AddMonoidAlgebra.mapDomain_single, sub_eq_zero] at h_zero
    exact (_root_.AddCon.eq c').mp
      ((AddMonoidAlgebra.single_left_inj (one_ne_zero : (1 : ℤ) ≠ 0)).mp h_zero)

/-- **Rédei's theorem** on finite direct products `ι → ℕ`: every additive congruence `c` on
`ι → ℕ` (`ι` finite) is finitely generated. -/
theorem exists_finset_addConGen_eq_pi {ι : Type*} [Finite ι] (c : AddCon (ι → ℕ)) :
    ∃ F : Finset ((ι → ℕ) × (ι → ℕ)), addConGen (fun a b ↦ (a, b) ∈ F) = c := by
  classical
  let e : (ι →₀ ℕ) ≃+ (ι → ℕ) := Finsupp.addEquivFunOnFinite
  obtain ⟨F₀, hF₀⟩ := exists_finset_addConGen_eq (mapAddEquiv e.symm c)
  refine ⟨F₀.image (Prod.map e e), ?_⟩
  have hrel : (fun x y : ι → ℕ ↦ (x, y) ∈ F₀.image (Prod.map e e)) =
      fun x y : ι → ℕ ↦ (e.symm x, e.symm y) ∈ F₀ := by
    ext x y
    simp only [Finset.mem_image, Prod.map, Prod.ext_iff]
    exact ⟨fun ⟨⟨u, v⟩, huv, hu, hv⟩ ↦ by simpa [← hu, ← hv] using huv,
      fun h ↦ ⟨(e.symm x, e.symm y), h, e.apply_symm_apply x, e.apply_symm_apply y⟩⟩
  rw [hrel, ← mapAddEquiv_addConGen e (fun u v ↦ (u, v) ∈ F₀), hF₀, mapAddEquiv_mapAddEquiv_symm]

/-- **Rédei's theorem**: every additive congruence `c` on a finitely generated additive commutative
monoid `M` is finitely generated. -/
theorem exists_finset_addConGen_eq_of_fg {M : Type*} [AddCommMonoid M]
    (hM : (⊤ : AddSubmonoid M).FG) (c : AddCon M) :
    ∃ F : Finset (M × M), addConGen (fun x y ↦ (x, y) ∈ F) = c := by
  classical
  -- Step 1: Choose a finite generating set `S` and form the surjective presentation `(S → ℕ) →+ M`.
  obtain ⟨S, hS⟩ := AddSubmonoid.isAddFG_iff.mp hM
  let Φ : (S → ℕ) →+ M :=
    { toFun := fun a ↦ ∑ s : S, a s • s.1
      map_zero' := Finset.sum_eq_zero fun s _ ↦ zero_nsmul s.1
      map_add' := fun a b ↦ by
        dsimp
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun x _ ↦ add_nsmul _ _ _ }
  have hΦ_surj : Function.Surjective Φ := fun m ↦ by
    have hm : m ∈ AddSubmonoid.closure (S : Set M) := by rw [hS]; trivial
    induction hm using AddSubmonoid.closure_induction with
    | mem s hs =>
      refine ⟨Pi.single ⟨s, hs⟩ 1, ?_⟩
      dsimp only [Φ, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
      rw [Fintype.sum_eq_single ⟨s, hs⟩
        (fun j hj ↦ by simp only [Pi.single_eq_of_ne hj, zero_nsmul])]
      simp only [Pi.single_eq_same, one_nsmul]
    | zero => exact ⟨0, map_zero Φ⟩
    | add x y _ _ ihx ihy =>
      rcases ihx with ⟨ax, rfl⟩
      rcases ihy with ⟨ay, rfl⟩
      exact ⟨ax + ay, map_add Φ ax ay⟩
  -- Step 2: Pull back `c` along `Φ`, finitely generate on `S → ℕ`, and push forward via `Φ × Φ`.
  obtain ⟨F₀, hF₀⟩ := exists_finset_addConGen_eq_pi (c.comap Φ Φ.map_add)
  let g : (S → ℕ) × (S → ℕ) → M × M := Prod.map Φ Φ
  refine ⟨F₀.image g, le_antisymm ?_ ?_⟩
  · rw [addConGen_le]
    intro x y hxy
    rcases Finset.mem_image.mp hxy with ⟨⟨u, v⟩, huv, hpair⟩
    dsimp only [g, Prod.map] at hpair
    rcases Prod.ext_iff.mp hpair with ⟨rfl, rfl⟩
    have hc₀ : c.comap Φ Φ.map_add u v := by rw [← hF₀]; exact AddConGen.Rel.of u v huv
    exact hc₀
  · intro x y hxy
    obtain ⟨a, rfl⟩ := hΦ_surj x
    obtain ⟨b, rfl⟩ := hΦ_surj y
    have hc₀ : addConGen (fun u v ↦ (u, v) ∈ F₀) a b := by rw [hF₀]; exact hxy
    have hle : addConGen (fun u v ↦ (u, v) ∈ F₀) ≤
        (addConGen (fun x y ↦ (x, y) ∈ F₀.image g)).comap Φ Φ.map_add := by
      rw [addConGen_le]
      intro u v huv
      exact AddConGen.Rel.of (Φ u) (Φ v) (Finset.mem_image.mpr ⟨(u, v), huv, rfl⟩)
    exact hle hc₀

end AddCon

end RedeiTheorem

section MarkovReachability

namespace AddCon

open _root_.AddCon (addConGen_le)

variable {M : Type*} [AddCommMonoid M]

/-- An elementary Markov step between `x, y : M` in an additive commutative monoid `M` with
respect to a set of generator pairs `F : Set (M × M)`: there exist `(u, v) ∈ F` and a translation
`w : M` such that `(x, y) = (w + u, w + v)` or `(x, y) = (w + v, w + u)`. -/
def IsMarkovStep (F : Set (M × M)) (x y : M) : Prop :=
  ∃ p ∈ F, ∃ w : M, (x = w + p.1 ∧ y = w + p.2) ∨ (x = w + p.2 ∧ y = w + p.1)

/-- Unfolding characterization of `IsMarkovStep`. -/
lemma isMarkovStep_iff (F : Set (M × M)) (x y : M) :
    IsMarkovStep F x y ↔
      ∃ p ∈ F, ∃ w : M, (x = w + p.1 ∧ y = w + p.2) ∨ (x = w + p.2 ∧ y = w + p.1) := by
  rfl

/-- Unordered-pair characterization of an elementary Markov step: `IsMarkovStep F x y` holds if
and only if `{x, y} = {w + p.1, w + p.2}` for some `p ∈ F` and `w : M`. -/
lemma isMarkovStep_iff_pair_eq (F : Set (M × M)) (x y : M) :
    IsMarkovStep F x y ↔ ∃ p ∈ F, ∃ w : M, ({x, y} : Set M) = {w + p.1, w + p.2} := by
  simp only [isMarkovStep_iff, Set.pair_eq_pair_iff]

/-- No elementary Markov step exists with respect to the empty generator set. -/
@[simp]
lemma isMarkovStep_empty_iff (x y : M) :
    IsMarkovStep (∅ : Set (M × M)) x y ↔ False := by
  simp only [isMarkovStep_iff, Set.mem_empty_iff_false, false_and, exists_false]

/-- Every generator pair `(u, v) ∈ F` defines an elementary Markov step. -/
lemma IsMarkovStep.of_mem {F : Set (M × M)} {u v : M} (h : (u, v) ∈ F) :
    IsMarkovStep F u v :=
  ⟨(u, v), h, 0, Or.inl ⟨(zero_add u).symm, (zero_add v).symm⟩⟩

/-- Every translated generator pair `(w + u, w + v)` with `(u, v) ∈ F` defines an elementary
Markov step. -/
lemma IsMarkovStep.of_mem_add {F : Set (M × M)} {u v : M} (h : (u, v) ∈ F) (w : M) :
    IsMarkovStep F (w + u) (w + v) :=
  ⟨(u, v), h, w, Or.inl ⟨rfl, rfl⟩⟩

/-- Elementary Markov steps are symmetric. -/
@[symm]
lemma IsMarkovStep.symm {F : Set (M × M)} {x y : M} (h : IsMarkovStep F x y) :
    IsMarkovStep F y x := by
  rcases h with ⟨p, hp, w, hxy | hxy⟩
  · exact ⟨p, hp, w, Or.inr ⟨hxy.2, hxy.1⟩⟩
  · exact ⟨p, hp, w, Or.inl ⟨hxy.2, hxy.1⟩⟩

/-- Elementary Markov steps are closed under left translation by any `z : M`. -/
lemma IsMarkovStep.add_left {F : Set (M × M)} {x y : M} (z : M) (h : IsMarkovStep F x y) :
    IsMarkovStep F (z + x) (z + y) := by
  rcases h with ⟨p, hp, w, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · exact ⟨p, hp, z + w, Or.inl ⟨by rw [add_assoc], by rw [add_assoc]⟩⟩
  · exact ⟨p, hp, z + w, Or.inr ⟨by rw [add_assoc], by rw [add_assoc]⟩⟩

/-- Elementary Markov steps are closed under right translation by any `z : M`. -/
lemma IsMarkovStep.add_right {F : Set (M × M)} {x y : M} (z : M) (h : IsMarkovStep F x y) :
    IsMarkovStep F (x + z) (y + z) := by
  simpa only [add_comm z] using h.add_left z

/-- Elementary Markov steps are monotone in the generator set `F`. -/
@[gcongr]
lemma IsMarkovStep.mono {F G : Set (M × M)} (hFG : F ⊆ G) {x y : M} (h : IsMarkovStep F x y) :
    IsMarkovStep G x y := by
  rcases h with ⟨p, hp, w, hxy⟩
  exact ⟨p, hFG hp, w, hxy⟩

/-- Reachability between `x, y : M` in an additive commutative monoid `M` by a finite sequence of
elementary Markov steps with respect to `F : Set (M × M)`. -/
def IsMarkovReachable (F : Set (M × M)) (x y : M) : Prop :=
  Relation.EqvGen (IsMarkovStep F) x y

/-- Unfolding characterization of `IsMarkovReachable`. -/
lemma isMarkovReachable_iff (F : Set (M × M)) (x y : M) :
    IsMarkovReachable F x y ↔ Relation.EqvGen (IsMarkovStep F) x y := by
  rfl

/-- A single elementary Markov step implies Markov reachability. -/
lemma IsMarkovReachable.step {F : Set (M × M)} {x y : M} (h : IsMarkovStep F x y) :
    IsMarkovReachable F x y :=
  Relation.EqvGen.rel _ _ h

/-- Reflexivity of Markov reachability. -/
@[refl]
lemma IsMarkovReachable.refl (F : Set (M × M)) (x : M) : IsMarkovReachable F x x :=
  Relation.EqvGen.refl x

/-- Symmetry of Markov reachability. -/
@[symm]
lemma IsMarkovReachable.symm {F : Set (M × M)} {x y : M} (h : IsMarkovReachable F x y) :
    IsMarkovReachable F y x :=
  Relation.EqvGen.symm _ _ h

/-- Transitivity of Markov reachability. -/
lemma IsMarkovReachable.trans {F : Set (M × M)} {x y z : M} (h₁ : IsMarkovReachable F x y)
    (h₂ : IsMarkovReachable F y z) : IsMarkovReachable F x z :=
  Relation.EqvGen.trans _ _ _ h₁ h₂

/-- Markov reachability is closed under left translation by any `z : M`. -/
lemma IsMarkovReachable.add_left {F : Set (M × M)} {x y : M} (z : M)
    (h : IsMarkovReachable F x y) : IsMarkovReachable F (z + x) (z + y) := by
  induction h with
  | rel a b hab => exact IsMarkovReachable.step (hab.add_left z)
  | refl a => exact IsMarkovReachable.refl F _
  | symm a b _ ih => exact ih.symm
  | trans a b c _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Markov reachability is closed under right translation by any `z : M`. -/
lemma IsMarkovReachable.add_right {F : Set (M × M)} {x y : M} (z : M)
    (h : IsMarkovReachable F x y) : IsMarkovReachable F (x + z) (y + z) := by
  simpa only [add_comm z] using h.add_left z

/-- Markov reachability is compatible with addition on both operands. -/
lemma IsMarkovReachable.add {F : Set (M × M)} {x₁ x₂ y₁ y₂ : M}
    (hx : IsMarkovReachable F x₁ x₂) (hy : IsMarkovReachable F y₁ y₂) :
    IsMarkovReachable F (x₁ + y₁) (x₂ + y₂) :=
  (hx.add_right y₁).trans (hy.add_left x₂)

/-- Markov reachability is monotone in the generator set `F`. -/
@[gcongr]
lemma IsMarkovReachable.mono {F G : Set (M × M)} (hFG : F ⊆ G) {x y : M}
    (h : IsMarkovReachable F x y) : IsMarkovReachable G x y := by
  induction h with
  | rel a b hab => exact IsMarkovReachable.step (hab.mono hFG)
  | refl a => exact IsMarkovReachable.refl G a
  | symm a b _ ih => exact ih.symm
  | trans a b c _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Two elements are Markov reachable with respect to `∅` if and only if they are equal. -/
@[simp]
lemma isMarkovReachable_empty_iff (x y : M) :
    IsMarkovReachable (∅ : Set (M × M)) x y ↔ x = y := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ IsMarkovReachable.refl ∅ x⟩
  induction h with
  | rel _ _ hab => exact ((isMarkovStep_empty_iff _ _).mp hab).elim
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- The additive congruence on an additive commutative monoid `M` relating two elements when they
are connected by a finite sequence of elementary Markov steps from `F : Set (M × M)`. -/
def markovAddCon (F : Set (M × M)) : AddCon M where
  r := IsMarkovReachable F
  iseqv := Relation.EqvGen.is_equivalence (IsMarkovStep F)
  add' hx hy := hx.add hy

/-- The relation of `markovAddCon F` is `IsMarkovReachable F`. -/
@[simp, grind =]
lemma markovAddCon_rel (F : Set (M × M)) (x y : M) :
    markovAddCon F x y ↔ IsMarkovReachable F x y := by
  rfl

/-- For any set of pairs `F : Set (M × M)` in an additive commutative monoid `M`, the Markov
reachability congruence coincides with the additive congruence generated by `F`. -/
theorem markovAddCon_eq_addConGen (F : Set (M × M)) :
    markovAddCon F = addConGen (fun u v ↦ (u, v) ∈ F) := by
  apply le_antisymm
  · intro x y hxy
    induction hxy with
    | rel a b hab =>
      rcases hab with ⟨p, hp, w, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · exact (addConGen _).add' ((addConGen _).refl w) (AddConGen.Rel.of p.1 p.2 hp)
      · exact (addConGen _).symm
          ((addConGen _).add' ((addConGen _).refl w) (AddConGen.Rel.of p.1 p.2 hp))
    | refl a => exact (addConGen _).refl a
    | symm a b _ ih => exact (addConGen _).symm ih
    | trans a b c _ _ ih₁ ih₂ => exact (addConGen _).trans ih₁ ih₂
  · refine addConGen_le.mpr fun u v huv ↦ ?_
    exact IsMarkovReachable.step (IsMarkovStep.of_mem huv)

/-- Two elements `a, b : M` in an additive commutative monoid `M` are related by the additive
congruence generated by `F : Set (M × M)` if and only if they are Markov reachable via `F`. -/
theorem addConGen_iff_isMarkovReachable (F : Set (M × M)) (a b : M) :
    addConGen (fun u v ↦ (u, v) ∈ F) a b ↔ IsMarkovReachable F a b := by
  rw [← markovAddCon_eq_addConGen]
  rfl

/-- Because elementary Markov steps are symmetric, Markov reachability coincides with the
reflexive-transitive closure of `IsMarkovStep F`. -/
lemma isMarkovReachable_iff_reflTransGen (F : Set (M × M)) (a b : M) :
    IsMarkovReachable F a b ↔ Relation.ReflTransGen (IsMarkovStep F) a b := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · induction h with
    | rel x y hxy => exact Relation.ReflTransGen.single hxy
    | refl x => exact Relation.ReflTransGen.refl
    | symm x y _ ih =>
      clear * - ih
      induction ih with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hbc ih' => exact Relation.ReflTransGen.head hbc.symm ih'
    | trans x y z _ _ ih₁ ih₂ => exact Relation.ReflTransGen.trans ih₁ ih₂
  · induction h with
    | refl => exact IsMarkovReachable.refl F _
    | tail _ hbc ih => exact ih.trans (IsMarkovReachable.step hbc)

/-- Two elements `a, b : M` in an additive commutative monoid `M` are Markov reachable via
`F : Set (M × M)` if and only if there exists a finite chain `γ : Fin (N + 1) → M` from `a` to
`b` of elementary Markov steps. -/
theorem isMarkovReachable_iff_exists_chain (F : Set (M × M)) (a b : M) :
    IsMarkovReachable F a b ↔ ∃ (N : ℕ) (γ : Fin (N + 1) → M),
      γ 0 = a ∧ γ (Fin.last N) = b ∧ ∀ k : Fin N, IsMarkovStep F (γ k.castSucc) (γ k.succ) := by
  rw [isMarkovReachable_iff_reflTransGen]
  refine ⟨fun h ↦ ?_, ?_⟩
  · induction h with
    | refl => exact ⟨0, fun _ ↦ a, rfl, rfl, fun k ↦ Fin.elim0 k⟩
    | @tail y z _ hyz ih =>
      rcases ih with ⟨N, γ, h0, hlast, hstep⟩
      refine ⟨N + 1, Fin.lastCases z γ, ?_, Fin.lastCases_last, ?_⟩
      · dsimp only
        have h0' : (0 : Fin (N + 1 + 1)) = (0 : Fin (N + 1)).castSucc := rfl
        rw [h0', Fin.lastCases_castSucc, h0]
      · intro k
        induction k using Fin.lastCases with
        | last =>
          simp only [Fin.lastCases_castSucc, hlast, Fin.succ_last, Fin.lastCases_last]
          exact hyz
        | cast i =>
          simp only [Fin.lastCases_castSucc, ← Fin.castSucc_succ]
          exact hstep i
  · rintro ⟨N, γ, rfl, rfl, hstep⟩
    induction N with
    | zero => exact Relation.ReflTransGen.refl
    | succ N ih =>
      refine Relation.ReflTransGen.tail
        (ih (fun i ↦ γ i.castSucc) (fun k ↦ ?_)) (hstep (Fin.last N))
      rw [Fin.castSucc_succ]
      exact hstep k.castSucc

-- Concrete positive and negative sanity checks for `IsMarkovStep` and `IsMarkovReachable` on `ℕ`.
example : IsMarkovStep ({((0 : ℕ), (1 : ℕ))} : Set (ℕ × ℕ)) 1 2 :=
  ⟨(0, 1), Set.mem_singleton _, 1, Or.inl ⟨by omega, by omega⟩⟩

example : ¬ IsMarkovStep (∅ : Set (ℕ × ℕ)) 0 1 := by
  simp only [isMarkovStep_empty_iff, not_false_eq_true]

example : ¬ IsMarkovStep ({((0 : ℕ), (2 : ℕ))} : Set (ℕ × ℕ)) 0 1 := by
  rintro ⟨p, hp, w, ⟨h0, h1⟩ | ⟨h0, h1⟩⟩ <;>
    rcases Set.mem_singleton_iff.mp hp with rfl <;> omega

example : IsMarkovReachable ({((0 : ℕ), (1 : ℕ))} : Set (ℕ × ℕ)) 1 2 :=
  IsMarkovReachable.step (IsMarkovStep.of_mem_add (Set.mem_singleton ((0 : ℕ), (1 : ℕ))) 1)

example : ¬ IsMarkovReachable (∅ : Set (ℕ × ℕ)) 0 1 := by
  simp only [isMarkovReachable_empty_iff, zero_ne_one, not_false_eq_true]

example : ¬ IsMarkovReachable ({((0 : ℕ), (2 : ℕ))} : Set (ℕ × ℕ)) 0 1 := by
  rw [isMarkovReachable_iff_reflTransGen]
  intro h
  have hmod : ∀ a b : ℕ,
      Relation.ReflTransGen (IsMarkovStep ({((0 : ℕ), (2 : ℕ))} : Set (ℕ × ℕ))) a b →
        a % 2 = b % 2 := by
    intro a b hab
    induction hab with
    | refl => rfl
    | tail _ hbc ih =>
      rcases hbc with ⟨p, hp, w, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;>
        rcases Set.mem_singleton_iff.mp hp with rfl <;> omega
  have h01 := hmod 0 1 h
  omega

end AddCon

end MarkovReachability

section LatticeCongruence

namespace AddSubgroup

variable {ι : Type*}

/-- The canonical coordinatewise additive monoid inclusion `(ι → ℕ) →+ (ι → ℤ)`. -/
def natCastPi (ι : Type*) : (ι → ℕ) →+ (ι → ℤ) where
  toFun a i := (a i : ℤ)
  map_zero' := by ext; simp
  map_add' a b := by ext; simp

/-- Coordinatewise evaluation of `natCastPi ι`. -/
@[simp, grind =]
lemma natCastPi_apply (a : ι → ℕ) (i : ι) : natCastPi ι a i = (a i : ℤ) := by
  rfl

/-- The coordinatewise inclusion `(ι → ℕ) →+ (ι → ℤ)` is injective. -/
theorem natCastPi_injective (ι : Type*) : Function.Injective (natCastPi ι) :=
  fun _ _ hab ↦ funext fun i ↦ Int.ofNat.inj (congr_fun hab i)

/-- The lattice congruence $\equiv_H$ on `ι → ℕ` induced by an additive subgroup
`H : AddSubgroup (ι → ℤ)`, relating `a, b : ι → ℕ` when `natCastPi ι a - natCastPi ι b ∈ H`. -/
def latticeAddCon (H : AddSubgroup (ι → ℤ)) : AddCon (ι → ℕ) where
  r a b := natCastPi ι a - natCastPi ι b ∈ H
  iseqv :=
    { refl := fun _ ↦ by simp [H.zero_mem]
      symm := fun {a b} h ↦ by rw [← neg_sub]; exact H.neg_mem h
      trans := fun {a b c} h₁ h₂ ↦ by
        have heq : natCastPi ι a - natCastPi ι c =
            (natCastPi ι a - natCastPi ι b) + (natCastPi ι b - natCastPi ι c) :=
          (sub_add_sub_cancel _ _ _).symm
        rw [heq]
        exact H.add_mem h₁ h₂ }
  add' {x₁ x₂ y₁ y₂} hx hy := by
    have heq : natCastPi ι (x₁ + y₁) - natCastPi ι (x₂ + y₂) =
        (natCastPi ι x₁ - natCastPi ι x₂) + (natCastPi ι y₁ - natCastPi ι y₂) := by
      simp only [map_add, add_sub_add_comm]
    rw [heq]
    exact H.add_mem hx hy

/-- Two vectors `a, b : ι → ℕ` are related by `latticeAddCon H` if and only if
`natCastPi ι a - natCastPi ι b ∈ H`. -/
@[simp, grind =]
lemma latticeAddCon_rel (H : AddSubgroup (ι → ℤ)) (a b : ι → ℕ) :
    latticeAddCon H a b ↔ natCastPi ι a - natCastPi ι b ∈ H := by
  rfl

/-- The lattice congruence `latticeAddCon H` is monotone in `H`. -/
@[gcongr]
lemma latticeAddCon_mono {H₁ H₂ : AddSubgroup (ι → ℤ)} (h : H₁ ≤ H₂) :
    latticeAddCon H₁ ≤ latticeAddCon H₂ :=
  fun _ _ hab ↦ h hab

/-- **Finite Markov basis theorem**: for every finite index type `ι` and every additive subgroup
`H : AddSubgroup (ι → ℤ)`, the lattice congruence `latticeAddCon H` admits a finite Markov basis
`B : Finset ((ι → ℕ) × (ι → ℕ))` of pairs with difference in `H` that generates
`latticeAddCon H` and connects any two `H`-congruent vectors by a finite Markov chain. -/
theorem exists_markov_basis [Finite ι] (H : AddSubgroup (ι → ℤ)) :
    ∃ B : Finset ((ι → ℕ) × (ι → ℕ)),
      (∀ p ∈ B, natCastPi ι p.1 - natCastPi ι p.2 ∈ H) ∧
      addConGen (fun u v ↦ (u, v) ∈ B) = latticeAddCon H ∧
      ∀ a b : ι → ℕ, natCastPi ι a - natCastPi ι b ∈ H ↔
        ∃ (N : ℕ) (γ : Fin (N + 1) → (ι → ℕ)), γ 0 = a ∧ γ (Fin.last N) = b ∧
          ∀ k : Fin N, ∃ p ∈ B, ∃ w : ι → ℕ,
            ({γ k.castSucc, γ k.succ} : Set (ι → ℕ)) = {w + p.1, w + p.2} := by
  obtain ⟨B, hB⟩ := AddCon.exists_finset_addConGen_eq_pi (latticeAddCon H)
  refine ⟨B, fun p hp ↦ ?_, hB, fun a b ↦ ?_⟩
  · rw [← latticeAddCon_rel, ← hB]
    exact AddConGen.Rel.of p.1 p.2 hp
  · have hmem : (fun u v ↦ (u, v) ∈ B) =
        (fun u v ↦ (u, v) ∈ (B : Set ((ι → ℕ) × (ι → ℕ)))) := rfl
    rw [← latticeAddCon_rel, ← hB, hmem,
      AddCon.addConGen_iff_isMarkovReachable (B : Set ((ι → ℕ) × (ι → ℕ))),
      AddCon.isMarkovReachable_iff_exists_chain]
    simp only [AddCon.isMarkovStep_iff_pair_eq, Finset.mem_coe]

/-- Chosen finite Markov basis $\mathcal{M}_H$ for an additive subgroup
`H : AddSubgroup (ι → ℤ)` over a finite index type `ι`. -/
noncomputable def markovBasis [Finite ι] (H : AddSubgroup (ι → ℤ)) :
    Finset ((ι → ℕ) × (ι → ℕ)) :=
  (exists_markov_basis H).choose

/-- Every pair `(u, v)` in `markovBasis H` satisfies `natCastPi ι u - natCastPi ι v ∈ H`. -/
theorem sub_mem_of_mem_markovBasis [Finite ι] (H : AddSubgroup (ι → ℤ))
    {p : (ι → ℕ) × (ι → ℕ)} (hp : p ∈ markovBasis H) :
    natCastPi ι p.1 - natCastPi ι p.2 ∈ H :=
  (exists_markov_basis H).choose_spec.1 p hp

/-- The chosen finite Markov basis `markovBasis H` generates the lattice congruence
`latticeAddCon H` on `ι → ℕ`. -/
theorem addConGen_markovBasis [Finite ι] (H : AddSubgroup (ι → ℤ)) :
    addConGen (fun u v ↦ (u, v) ∈ markovBasis H) = latticeAddCon H :=
  (exists_markov_basis H).choose_spec.2.1

/-- For any finite index type `ι` and additive subgroup `H : AddSubgroup (ι → ℤ)`, two vectors
`a, b : ι → ℕ` satisfy `natCastPi ι a - natCastPi ι b ∈ H` if and only if they are connected by
a finite chain of elementary Markov moves from `markovBasis H`. -/
theorem sub_mem_iff_exists_markov_chain [Finite ι] (H : AddSubgroup (ι → ℤ)) (a b : ι → ℕ) :
    natCastPi ι a - natCastPi ι b ∈ H ↔
      ∃ (N : ℕ) (γ : Fin (N + 1) → (ι → ℕ)), γ 0 = a ∧ γ (Fin.last N) = b ∧
        ∀ k : Fin N, ∃ p ∈ markovBasis H, ∃ w : ι → ℕ,
          ({γ k.castSucc, γ k.succ} : Set (ι → ℕ)) = {w + p.1, w + p.2} :=
  (exists_markov_basis H).choose_spec.2.2 a b

/-- For any finite index type `ι` and additive subgroup `H : AddSubgroup (ι → ℤ)`, two vectors
`a, b : ι → ℕ` satisfy `natCastPi ι a - natCastPi ι b ∈ H` if and only if they are Markov
reachable via `markovBasis H`. -/
theorem sub_mem_iff_isMarkovReachable [Finite ι] (H : AddSubgroup (ι → ℤ)) (a b : ι → ℕ) :
    natCastPi ι a - natCastPi ι b ∈ H ↔
      AddCon.IsMarkovReachable (markovBasis H : Set ((ι → ℕ) × (ι → ℕ))) a b := by
  rw [← latticeAddCon_rel, ← addConGen_markovBasis]
  exact AddCon.addConGen_iff_isMarkovReachable _ a b

/-- The canonical additive monoid homomorphism `(ι → ℕ) →+ (ι → ℤ) ⧸ H` obtained by composing
`natCastPi ι` with the quotient projection onto `(ι → ℤ) ⧸ H`. -/
def quotientMonoidHom (H : AddSubgroup (ι → ℤ)) : (ι → ℕ) →+ (ι → ℤ) ⧸ H :=
  (QuotientAddGroup.mk' H).comp (natCastPi ι)

/-- Evaluation of `quotientMonoidHom H` at `a : ι → ℕ`. -/
@[simp, grind =]
lemma quotientMonoidHom_apply (H : AddSubgroup (ι → ℤ)) (a : ι → ℕ) :
    quotientMonoidHom H a = QuotientAddGroup.mk (natCastPi ι a) := by
  rfl

/-- Two vectors `a, b : ι → ℕ` have equal images under `quotientMonoidHom H` if and only if they
are related by `latticeAddCon H`. -/
lemma quotientMonoidHom_eq_iff (H : AddSubgroup (ι → ℤ)) (a b : ι → ℕ) :
    quotientMonoidHom H a = quotientMonoidHom H b ↔ latticeAddCon H a b := by
  rw [quotientMonoidHom_apply, quotientMonoidHom_apply, ← sub_eq_zero,
    ← QuotientAddGroup.mk_sub, QuotientAddGroup.eq_zero_iff, latticeAddCon_rel]

/-- The lattice congruence `latticeAddCon H` coincides with the congruence kernel of
`quotientMonoidHom H`. -/
lemma latticeAddCon_eq_ker (H : AddSubgroup (ι → ℤ)) :
    latticeAddCon H = _root_.AddCon.ker (quotientMonoidHom H) := by
  ext a b
  exact (quotientMonoidHom_eq_iff H a b).symm

/-- The image quotient submonoid $P_H = q_H(\iota \to \mathbb{N}) \le (\iota \to \mathbb{Z})
\mathbin{/} H$ associated to an additive subgroup `H : AddSubgroup (ι → ℤ)`. -/
def quotientMonoid (H : AddSubgroup (ι → ℤ)) : AddSubmonoid ((ι → ℤ) ⧸ H) :=
  AddMonoidHom.mrange (quotientMonoidHom H)

/-- Membership characterization for `quotientMonoid H`. -/
lemma mem_quotientMonoid_iff (H : AddSubgroup (ι → ℤ)) (x : (ι → ℤ) ⧸ H) :
    x ∈ quotientMonoid H ↔ ∃ a : ι → ℕ, QuotientAddGroup.mk (natCastPi ι a) = x := by
  rfl

/-- Every image `quotientMonoidHom H a` belongs to `quotientMonoid H`. -/
lemma quotientMonoidHom_mem_quotientMonoid (H : AddSubgroup (ι → ℤ)) (a : ι → ℕ) :
    quotientMonoidHom H a ∈ quotientMonoid H :=
  AddMonoidHom.mem_mrange.mpr ⟨a, rfl⟩

/-- Every coset `QuotientAddGroup.mk (natCastPi ι a)` belongs to `quotientMonoid H`. -/
@[simp]
lemma mk_natCastPi_mem_quotientMonoid (H : AddSubgroup (ι → ℤ)) (a : ι → ℕ) :
    QuotientAddGroup.mk (natCastPi ι a) ∈ quotientMonoid H :=
  quotientMonoidHom_mem_quotientMonoid H a

/-- As an additive submonoid of the abelian group `(ι → ℤ) ⧸ H`, the quotient monoid
`quotientMonoid H` is cancellative. -/
theorem isCancelAdd_quotientMonoid (H : AddSubgroup (ι → ℤ)) :
    IsCancelAdd (quotientMonoid H) :=
  inferInstance

private lemma quotientMonoidHom_eq_sum_single [Fintype ι] [DecidableEq ι]
    (H : AddSubgroup (ι → ℤ)) (a : ι → ℕ) :
    quotientMonoidHom H a = ∑ i : ι, a i • quotientMonoidHom H (Pi.single i 1) := by
  have ha : a = ∑ i : ι, a i • Pi.single i (1 : ℕ) := by
    ext k
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  conv_lhs => rw [ha]
  simp only [map_sum, map_nsmul]

/-- When `ι` is finite, `quotientMonoid H` equals the additive submonoid of `(ι → ℤ) ⧸ H`
generated by the images `quotientMonoidHom H (Pi.single i 1)` of the standard basis vectors of
`ι → ℕ`. -/
theorem quotientMonoid_eq_closure_single [Finite ι] [DecidableEq ι] (H : AddSubgroup (ι → ℤ)) :
    quotientMonoid H =
      AddSubmonoid.closure (Set.range fun i : ι ↦ quotientMonoidHom H (Pi.single i 1)) := by
  cases nonempty_fintype ι
  refine le_antisymm ?_ ?_
  · rintro _ ⟨a, rfl⟩
    rw [quotientMonoidHom_eq_sum_single H a]
    exact AddSubmonoid.sum_mem _ fun i _ ↦
      AddSubmonoid.nsmul_mem _ (AddSubmonoid.subset_closure (Set.mem_range_self i)) (a i)
  · refine AddSubmonoid.closure_le.mpr ?_
    rintro _ ⟨i, rfl⟩
    exact quotientMonoidHom_mem_quotientMonoid H (Pi.single i 1)

/-- When `ι` is finite, `quotientMonoid H` is finitely generated as an additive monoid (generated
by the images of the standard basis vectors of `ι → ℕ`). -/
theorem quotientMonoid_fg [Finite ι] (H : AddSubgroup (ι → ℤ)) :
    (⊤ : AddSubmonoid (quotientMonoid H)).FG := by
  classical
  cases nonempty_fintype ι
  let e : ι → quotientMonoid H := fun i ↦
    ⟨quotientMonoidHom H (Pi.single i 1), quotientMonoidHom_mem_quotientMonoid H (Pi.single i 1)⟩
  refine AddSubmonoid.isAddFG_iff.mpr ⟨Finset.univ.image e, ?_⟩
  rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, eq_top_iff]
  rintro ⟨x, a, rfl⟩ _
  have heq : (⟨quotientMonoidHom H a, a, rfl⟩ : quotientMonoid H) = ∑ i : ι, a i • e i := by
    refine Subtype.ext ?_
    rw [AddSubmonoidClass.coe_finsetSum]
    exact (quotientMonoidHom_eq_sum_single H a).trans
      (Finset.sum_congr rfl fun i _ ↦ (AddSubmonoidClass.coe_nsmul (e i) (a i)).symm)
  rw [heq]
  exact AddSubmonoid.sum_mem _ fun i _ ↦
    AddSubmonoid.nsmul_mem _ (AddSubmonoid.subset_closure (Set.mem_range_self i)) (a i)

/-- The canonical additive isomorphism `(latticeAddCon H).Quotient ≃+ quotientMonoid H` between the
congruence quotient of `ι → ℕ` by `latticeAddCon H` and the image submonoid `quotientMonoid H`.
-/
noncomputable def quotientMonoidEquiv (H : AddSubgroup (ι → ℤ)) :
    (latticeAddCon H).Quotient ≃+ quotientMonoid H :=
  AddEquiv.ofBijective
    (_root_.AddCon.lift (latticeAddCon H) (AddMonoidHom.mrangeRestrict (quotientMonoidHom H))
      fun a b hab ↦ Subtype.ext ((quotientMonoidHom_eq_iff H a b).mpr hab))
    ⟨fun x y hxy ↦ by
      obtain ⟨a, rfl⟩ := _root_.AddCon.mk'_surjective x
      obtain ⟨b, rfl⟩ := _root_.AddCon.mk'_surjective y
      exact (_root_.AddCon.eq (latticeAddCon H)).mpr
        ((quotientMonoidHom_eq_iff H a b).mp (Subtype.ext_iff.mp hxy)),
     fun ⟨_, a, rfl⟩ ↦ ⟨(latticeAddCon H).mk' a, rfl⟩⟩

/-- Evaluation of `quotientMonoidEquiv H` on the congruence class of `a : ι → ℕ`. -/
@[simp, grind =]
lemma coe_quotientMonoidEquiv_coe (H : AddSubgroup (ι → ℤ)) (a : ι → ℕ) :
    (quotientMonoidEquiv H (a : (latticeAddCon H).Quotient) : (ι → ℤ) ⧸ H) =
      QuotientAddGroup.mk (natCastPi ι a) := by
  rfl

/-- Value of `quotientMonoidEquiv H` on the congruence class of `a : ι → ℕ`. -/
lemma quotientMonoidEquiv_apply (H : AddSubgroup (ι → ℤ)) (a : ι → ℕ) :
    quotientMonoidEquiv H (a : (latticeAddCon H).Quotient) =
      ⟨QuotientAddGroup.mk (natCastPi ι a), mk_natCastPi_mem_quotientMonoid H a⟩ :=
  Subtype.ext (coe_quotientMonoidEquiv_coe H a)

/-- Evaluation of `quotientMonoidEquiv H` on `(latticeAddCon H).mk' a`. -/
lemma coe_quotientMonoidEquiv_mk (H : AddSubgroup (ι → ℤ)) (a : ι → ℕ) :
    (quotientMonoidEquiv H ((latticeAddCon H).mk' a) : (ι → ℤ) ⧸ H) =
      quotientMonoidHom H a := by
  rfl

/-- The inverse of `quotientMonoidEquiv H` maps the coset of `a` back to the congruence class of
`a`. -/
@[simp, grind =]
lemma quotientMonoidEquiv_symm_apply (H : AddSubgroup (ι → ℤ)) (a : ι → ℕ)
    (ha : QuotientAddGroup.mk (natCastPi ι a) ∈ quotientMonoid H) :
    (quotientMonoidEquiv H).symm ⟨QuotientAddGroup.mk (natCastPi ι a), ha⟩ =
      (a : (latticeAddCon H).Quotient) := by
  apply (quotientMonoidEquiv H).injective
  rw [AddEquiv.apply_symm_apply]
  rfl

-- Sanity check verifying `markovBasis` and `latticeAddCon` on `ℤ · (1, 1) ≤ (Fin 2 → ℤ)`.
example :
    let H := _root_.AddSubgroup.zmultiples (fun _ : Fin 2 ↦ (1 : ℤ))
    let a : Fin 2 → ℕ := ![2, 1]
    let b : Fin 2 → ℕ := ![1, 0]
    let c : Fin 2 → ℕ := ![0, 1]
    (latticeAddCon H a b ∧
      AddCon.IsMarkovReachable (markovBasis H : Set ((Fin 2 → ℕ) × (Fin 2 → ℕ))) a b) ∧
      ¬ latticeAddCon H b c := by
  intro H a b c
  have hab : natCastPi (Fin 2) a - natCastPi (Fin 2) b ∈ H := by
    refine ⟨1, ?_⟩
    ext i
    fin_cases i <;> rfl
  have hbc : natCastPi (Fin 2) b - natCastPi (Fin 2) c ∉ H := by
    rintro ⟨k, hk⟩
    have h0 := congr_fun hk 0
    have h1 := congr_fun hk 1
    dsimp [natCastPi, b, c] at h0 h1
    omega
  exact ⟨⟨hab, (sub_mem_iff_isMarkovReachable H a b).mp hab⟩, hbc⟩

end AddSubgroup

end LatticeCongruence

end PaperLib
