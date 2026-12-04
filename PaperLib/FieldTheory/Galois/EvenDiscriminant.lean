/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.FieldTheory.GaloisGroups.Discriminant.Basic

import TauCeti.FieldTheory.GaloisGroups.Cubic

/-!
# Vandermonde Sign Rigidity, Cubic Galois Actions, and Even Polynomial Discriminants

Building on `TauCeti.RingTheory.Polynomial.Resultant.Discriminant`,
`TauCeti.FieldTheory.GaloisGroups.Discriminant.Basic`, and
`TauCeti.FieldTheory.GaloisGroups.Cubic`, this module develops domain-level Vandermonde sign
rigidity for algebra endomorphisms permuting an injective root tuple, degree-three transitive
permutation and cubic Galois action theorems (including cyclic `3`-cycle automorphisms over normal
extensions), root-negation symmetry `Polynomial.rootSetNegEquiv` and its Galois equivariance on
even polynomials `Q(X^2) = Polynomial.expand R 2 Q`, universal split and monic discriminant
formulas `disc(Q(X^2)) = (-1)^n 4^n Q(0) disc(Q)^2` over arbitrary commutative rings, and concrete
rational cubic and biquadratic examples.

## Main definitions

* `Polynomial.permOfMapsToRange`: induced permutation of `Fin n` from an algebra automorphism
  stabilizing the range of an injective tuple.
* `Polynomial.rootSetNegEquiv`: root-negation involution `r ↦ -r` on
  `(Polynomial.expand F 2 Q).rootSet E`.

## Main results

* `Polynomial.perm_mem_alternatingGroup_of_prod_sub_sq_eq_sq`,
  `Polynomial.permOfMapsToRange_mem_alternatingGroup`: domain-level Vandermonde sign rigidity and
  induced range-stabilizer permutations.
* `Equiv.Perm.alternatingGroup_le_of_isPretransitive_of_card_eq_three`,
  `Equiv.Perm.exists_mem_cyclic_of_isPretransitive_of_card_eq_three`,
  `Polynomial.Gal.alternatingGroup_le_galActionHom_range_of_irreducible_cubic`,
  `Polynomial.Gal.galActionHom_range_eq_alternatingGroup_iff_isSquare_discr`,
  `Polynomial.exists_algEquiv_cyclic_of_irreducible_natDegree_eq_three`: transitive degree-three
  permutation groups and Galois groups of irreducible cubics.
* `Polynomial.mem_rootSet_expand_two_iff`, `Polynomial.neg_mem_rootSet_expand_two`,
  `Polynomial.galActionHom_commute_rootSetNegEquiv`: root-negation symmetry on `Q(X^2)` and Galois
  equivariance.
* `Polynomial.discr_expand_two_prod_X_sub_C_sq`, `Polynomial.Monic.discr_expand_two`,
  `Polynomial.Monic.isSquare_discr_expand_two`: universal discriminant formulas and squareness
  criterion for even polynomials over arbitrary commutative rings.
* `Polynomial.irreducible_X_pow_three_sub_three_mul_X_add_one`,
  `Polynomial.discr_X_pow_three_sub_three_mul_X_add_one`,
  `Polynomial.range_galActionHom_X_pow_three_sub_three_mul_X_add_one_eq_alternatingGroup`,
  `Polynomial.expand_two_X_sq_add_X_add_one`, `Polynomial.discr_X_pow_four_add_X_sq_add_one`,
  `Polynomial.isSquare_discr_X_pow_four_add_X_sq_add_one`: concrete rational cubic and biquadratic
  examples.

## References

* [S. Lang, *Algebra*][serge_lang_algebra] (2002), Springer New York, NY, Ch. VI,
  doi:10.1007/978-1-4613-0041-0, ISBN 978-0-387-95385-4.
* [J.-P. Serre, *Topics in Galois Theory*][serre-galois] (2008), A K Peters, Ltd., Wellesley, MA,
  ISBN 978-1-56881-412-4, MR2363329.
* [N. Bourbaki, *Algebra. II. Chapters 4--7*][bourbaki1981] (1990), Springer-Verlag, Berlin,
  ISBN 3-540-19375-8, MR1080964.
* [P. M. Cohn, *Basic algebra. Groups, rings and fields*][cohn_2003] (2003), London: Springer,
  doi:10.1007/978-0-85729-428-9, ISBN 1-85233-587-4, Zbl 1003.00001.

## Tags

Galois group, discriminant, Vandermonde, alternating group, cubic polynomial, even polynomial
-/

public section

open Finset Polynomial

section DomainVandermondeSign

namespace Polynomial

/-- Over a field $F$ with $\mathrm{char}(F) \ne 2$ and an integral domain $F$-algebra $E$, if
$v : \mathrm{Fin}\, n \to E$ is injective and $\prod_{i < j} (v_j - v_i)^2 = (\iota(d))^2$ for some
$d \in F$, then every $F$-algebra endomorphism $\sigma : E \to_F E$ permuting $v$ via
$\pi \in S_n$ ($\sigma(v_i) = v_{\pi(i)}$) satisfies $\pi \in A_n$. -/
theorem perm_mem_alternatingGroup_of_prod_sub_sq_eq_sq {n : ℕ} {F E : Type*} [Field F]
    [CommRing E] [IsDomain E] [Algebra F E] (hchar : ringChar F ≠ 2) {v : Fin n → E}
    (hv : Function.Injective v) {d : F}
    (hd : ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (v j - v i) ^ 2 = (algebraMap F E d) ^ 2)
    (σ : E →ₐ[F] E) {π : Equiv.Perm (Fin n)} (hπ : ∀ i : Fin n, σ (v i) = v (π i)) :
    π ∈ alternatingGroup (Fin n) := by
  -- Step 1: Relate the Vandermonde product Δ to `Matrix.det_vandermonde` and show Δ ≠ 0.
  let Δ : E := ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (v j - v i)
  have hΔ_det : Δ = (Matrix.vandermonde v).det := (Matrix.det_vandermonde v).symm
  have hΔ_ne : Δ ≠ 0 := hΔ_det ▸ Matrix.det_vandermonde_ne_zero_iff.mpr hv
  -- Step 2: Since Δ^2 = (ι d)^2 in a domain, σ fixes Δ, whereas σ(Δ) = sign(π) • Δ.
  have hsq : Δ ^ 2 = (algebraMap F E d) ^ 2 := by
    simpa only [Δ, ← Finset.prod_pow] using hd
  have hσΔ_fix : σ Δ = Δ := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
    · rw [h, σ.commutes]
    · rw [h, map_neg, σ.commutes]
  have hσΔ_sign : σ Δ = Equiv.Perm.sign π • Δ := by
    have hmap : σ Δ = ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (v (π j) - v (π i)) := by
      simp only [Δ, map_prod, map_sub, hπ]
    have hperm := π.prod_Ioi_comp_eq_sign_mul_prod
      (f := fun i j ↦ v j - v i) (fun i j ↦ by ring)
    simpa only [Units.smul_def, zsmul_eq_mul] using hmap.trans hperm
  -- Step 3: Rule out `sign π = -1` using `char F ≠ 2` and `Δ ≠ 0`.
  rw [Equiv.Perm.mem_alternatingGroup]
  rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h
  · exact h
  · exfalso
    rw [hσΔ_fix, h, Units.smul_def, Units.val_neg, Units.val_one, neg_one_zsmul] at hσΔ_sign
    have h2Δ : (2 : E) * Δ = 0 := by
      calc (2 : E) * Δ = Δ - -Δ := by ring
        _ = 0 := by rw [← hσΔ_sign, sub_self]
    have h2E : (2 : E) = 0 := (mul_eq_zero.mp h2Δ).resolve_right hΔ_ne
    have h2F : (2 : F) = 0 :=
      (map_eq_zero_iff (algebraMap F E) (algebraMap F E).injective).mp
        (by simpa only [map_ofNat] using h2E)
    exact Ring.two_ne_zero hchar h2F

/-- Given an injective tuple $v : \mathrm{Fin}\, n \to E$ and an $F$-algebra automorphism $\sigma$
stabilizing $\mathrm{range}(v)$, the induced permutation of $\mathrm{Fin}\, n$ transporting
$\sigma$ along $v$. -/
@[expose] noncomputable def permOfMapsToRange {n : ℕ} {F E : Type*} [CommSemiring F] [Semiring E]
    [Algebra F E] {v : Fin n → E} (hv : Function.Injective v) (σ : E ≃ₐ[F] E)
    (hσ : Set.MapsTo σ (Set.range v) (Set.range v)) : Equiv.Perm (Fin n) :=
  (Equiv.ofInjective v hv).trans
    ((Equiv.ofBijective (fun x : Set.range v ↦ (⟨σ x.1, hσ x.2⟩ : Set.range v))
      (Finite.injective_iff_bijective.mp fun _ _ h ↦
        Subtype.ext (σ.injective (Subtype.ext_iff.mp h)))).trans
      (Equiv.ofInjective v hv).symm)

/-- Explicit formula for `Polynomial.permOfMapsToRange` via `Equiv.ofInjective`. -/
theorem permOfMapsToRange_def {n : ℕ} {F E : Type*} [CommSemiring F] [Semiring E]
    [Algebra F E] {v : Fin n → E} (hv : Function.Injective v) (σ : E ≃ₐ[F] E)
    (hσ : Set.MapsTo σ (Set.range v) (Set.range v)) :
    permOfMapsToRange hv σ hσ =
      (Equiv.ofInjective v hv).trans
        ((Equiv.ofBijective (fun x : Set.range v ↦ (⟨σ x.1, hσ x.2⟩ : Set.range v))
          (Finite.injective_iff_bijective.mp fun _ _ h ↦
            Subtype.ext (σ.injective (Subtype.ext_iff.mp h)))).trans
          (Equiv.ofInjective v hv).symm) := rfl

/-- Evaluating $v$ at `Polynomial.permOfMapsToRange hv σ hσ i` gives $\sigma(v_i)$. -/
theorem apply_permOfMapsToRange {n : ℕ} {F E : Type*} [CommSemiring F] [Semiring E] [Algebra F E]
    {v : Fin n → E} (hv : Function.Injective v) (σ : E ≃ₐ[F] E)
    (hσ : Set.MapsTo σ (Set.range v) (Set.range v)) (i : Fin n) :
    v (permOfMapsToRange hv σ hσ i) = σ (v i) := by
  let ev : Fin n ≃ Set.range v := Equiv.ofInjective v hv
  change (ev (ev.symm ⟨σ (ev i).1, hσ (ev i).2⟩)).1 = σ (v i)
  rw [Equiv.apply_symm_apply]
  rfl

/-- Over a field $F$ with $\mathrm{char}(F) \ne 2$, if $v : \mathrm{Fin}\, n \to E$ is an injective
tuple in an integral domain $F$-algebra $E$ with $\prod_{i < j} (v_j - v_i)^2 = (\iota(d))^2$, then
every $\sigma \in \mathrm{Aut}_F(E)$ stabilizing $\mathrm{range}(v)$ induces an even permutation
`Polynomial.permOfMapsToRange hv σ hσ ∈ alternatingGroup (Fin n)`. -/
theorem permOfMapsToRange_mem_alternatingGroup {n : ℕ} {F E : Type*} [Field F] [CommRing E]
    [IsDomain E] [Algebra F E] (hchar : ringChar F ≠ 2) {v : Fin n → E} (hv : Function.Injective v)
    {d : F} (hd : ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (v j - v i) ^ 2 = (algebraMap F E d) ^ 2)
    (σ : E ≃ₐ[F] E) (hσ : Set.MapsTo σ (Set.range v) (Set.range v)) :
    permOfMapsToRange hv σ hσ ∈ alternatingGroup (Fin n) :=
  perm_mem_alternatingGroup_of_prod_sub_sq_eq_sq hchar hv hd σ.toAlgHom fun i ↦
    (apply_permOfMapsToRange hv σ hσ i).symm

end Polynomial

end DomainVandermondeSign

section TransitiveDegreeThreeAndCubics

namespace Equiv.Perm

/-- Every transitive subgroup of the symmetric group on a $3$-element finite type contains
`alternatingGroup`. -/
theorem alternatingGroup_le_of_isPretransitive_of_card_eq_three {α : Type*} [Fintype α]
    [DecidableEq α] (hα : Fintype.card α = 3) (G : Subgroup (Equiv.Perm α))
    [MulAction.IsPretransitive G α] :
    alternatingGroup α ≤ G := by
  classical
  obtain ⟨a⟩ : Nonempty α := Fintype.card_pos_iff.mp (by omega)
  have hcard_orb : Fintype.card (MulAction.orbit G a) = 3 := by
    rw [← Nat.card_eq_fintype_card, MulAction.orbit_eq_univ G a, Nat.card_coe_set_eq,
      _root_.Set.ncard_univ, Nat.card_eq_fintype_card, hα]
  have hmul := hcard_orb ▸ MulAction.card_orbit_mul_card_stabilizer_eq_card_group G a
  have hstab : 0 < Fintype.card (MulAction.stabilizer G a) := Fintype.card_pos
  have hind := Subgroup.index_mul_card G
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_perm, hα,
    show Nat.factorial 3 = 6 by decide] at hind
  have hG_ge : 3 ≤ Fintype.card G := by nlinarith
  exact alternatingGroup_le_of_index_le_two (by nlinarith [hG_ge])

/-- In any transitive subgroup $G \le \mathrm{Perm}(\alpha)$ on a $3$-element finite type $\alpha$,
any three pairwise distinct elements $x_0, x_1, x_2 \in \alpha$ admit $g \in G$ cyclically mapping
$x_0 \mapsto x_1 \mapsto x_2 \mapsto x_0$. -/
theorem exists_mem_cyclic_of_isPretransitive_of_card_eq_three {α : Type*} [Fintype α]
    (hα : Fintype.card α = 3) (G : Subgroup (Equiv.Perm α))
    [MulAction.IsPretransitive G α] {x₀ x₁ x₂ : α} (h01 : x₀ ≠ x₁) (h12 : x₁ ≠ x₂)
    (h02 : x₀ ≠ x₂) :
    ∃ g ∈ G, g x₀ = x₁ ∧ g x₁ = x₂ ∧ g x₂ = x₀ := by
  classical
  let g : Equiv.Perm α := Equiv.swap x₀ x₁ * Equiv.swap x₁ x₂
  have hg_alt : g ∈ alternatingGroup α := by
    rw [Equiv.Perm.mem_alternatingGroup, map_mul, Equiv.Perm.sign_swap h01,
      Equiv.Perm.sign_swap h12]
    rfl
  refine ⟨g, alternatingGroup_le_of_isPretransitive_of_card_eq_three hα G hg_alt, ?_, ?_, ?_⟩
  · simp [g, Equiv.swap_apply_of_ne_of_ne h01 h02]
  · simp [g, Equiv.swap_apply_of_ne_of_ne h02.symm h12.symm]
  · simp [g]

end Equiv.Perm

namespace Polynomial

namespace Gal

/-- For an irreducible separable cubic polynomial $f \in F[X]$ splitting in $E / F$, the
alternating group on $f.\mathrm{rootSet}(E)$ is contained in
`(Polynomial.Gal.galActionHom f E).range`. -/
theorem alternatingGroup_le_galActionHom_range_of_irreducible_cubic {F E : Type*} [Field F]
    [Field E] [Algebra F E] [DecidableEq E] {f : F[X]} (hf : Irreducible f) (hsep : f.Separable)
    (hdeg : f.natDegree = 3) [hs : Fact ((f.map (algebraMap F E)).Splits)] :
    alternatingGroup (f.rootSet E) ≤ (galActionHom f E).range := by
  have hcard : Fintype.card (f.rootSet E) = 3 :=
    (card_rootSet_eq_natDegree hsep hs.out).trans hdeg
  have : MulAction.IsPretransitive f.Gal (f.rootSet E) := galAction_isPretransitive f E hf
  have : MulAction.IsPretransitive (galActionHom f E).range (f.rootSet E) := ⟨fun x y ↦ by
    obtain ⟨ϕ, rfl⟩ := MulAction.exists_smul_eq f.Gal x y
    exact ⟨⟨galActionHom f E ϕ, ϕ, rfl⟩, rfl⟩⟩
  exact Equiv.Perm.alternatingGroup_le_of_isPretransitive_of_card_eq_three hcard
    (galActionHom f E).range

/-- Away from characteristic $2$, the Galois action image `(Polynomial.Gal.galActionHom f E).range`
of an irreducible separable cubic $f \in F[X]$ splitting in $E / F$ equals
`alternatingGroup (f.rootSet E)` if and only if `IsSquare f.discr`. -/
theorem galActionHom_range_eq_alternatingGroup_iff_isSquare_discr {F E : Type*} [Field F]
    [Field E] [Algebra F E] [DecidableEq E] (hchar : ringChar F ≠ 2) {f : F[X]} (hf : Irreducible f)
    (hsep : f.Separable) (hdeg : f.natDegree = 3) [Fact ((f.map (algebraMap F E)).Splits)] :
    (galActionHom f E).range = alternatingGroup (f.rootSet E) ↔ IsSquare f.discr := by
  have hrange_le : (galActionHom f E).range ≤ alternatingGroup (f.rootSet E) ↔
      IsSquare f.discr := by
    have : Subsingleton (DecidableEq (f.rootSet E)) := inferInstance
    convert (sign_eq_one_iff_range_le_alternatingGroup f E).symm.trans
      (hsep.isSquare_discr_iff_sign_eq_one hchar).symm
  rw [← hrange_le]
  exact ⟨le_of_eq, fun hle ↦ le_antisymm hle
    (alternatingGroup_le_galActionHom_range_of_irreducible_cubic hf hsep hdeg)⟩

end Gal

/-- Over a normal field extension $E / F$, any irreducible cubic $f \in F[X]$ with three pairwise
distinct roots $\theta_0, \theta_1, \theta_2 \in f.\mathrm{rootSet}(E)$ admits an $F$-automorphism
$\sigma : E \simeq_F E$ cyclically mapping $\theta_0 \mapsto \theta_1 \mapsto \theta_2 \mapsto
\theta_0$. -/
theorem exists_algEquiv_cyclic_of_irreducible_natDegree_eq_three {F E : Type*} [Field F]
    [Field E] [Algebra F E] [Normal F E] {f : F[X]} (hf : Irreducible f)
    (hdeg : f.natDegree = 3) {θ₀ θ₁ θ₂ : E} (hθ₀ : θ₀ ∈ f.rootSet E) (hθ₁ : θ₁ ∈ f.rootSet E)
    (hθ₂ : θ₂ ∈ f.rootSet E) (h01 : θ₀ ≠ θ₁) (h12 : θ₁ ≠ θ₂) (h02 : θ₀ ≠ θ₂) :
    ∃ σ : E ≃ₐ[F] E, σ θ₀ = θ₁ ∧ σ θ₁ = θ₂ ∧ σ θ₂ = θ₀ := by
  classical
  -- Step 1: Use irreducibility and normality of `E / F` to show `f` splits in `E`.
  have hf0 : f ≠ 0 := hf.ne_zero
  have haeval0 : aeval θ₀ f = 0 := (mem_rootSet_of_ne hf0).mp hθ₀
  have hmin : minpoly F θ₀ = f * C f.leadingCoeff⁻¹ := (minpoly.eq_of_irreducible hf haeval0).symm
  have hlead0 : f.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hf0
  have hfeq : f = minpoly F θ₀ * C f.leadingCoeff := by
    rw [hmin, mul_assoc, ← C_mul, inv_mul_cancel₀ hlead0, C_1, mul_one]
  have hsplit : (f.map (algebraMap F E)).Splits := by
    rw [hfeq, Polynomial.map_mul, map_C]
    exact Splits.mul (Normal.splits ‹_› θ₀) (Splits.C _)
  have : Fact ((f.map (algebraMap F E)).Splits) := ⟨hsplit⟩
  -- Step 2: Show `f.rootSet E` has cardinality `3` from the three distinct roots and `deg f = 3`.
  let r₀ : f.rootSet E := ⟨θ₀, hθ₀⟩
  let r₁ : f.rootSet E := ⟨θ₁, hθ₁⟩
  let r₂ : f.rootSet E := ⟨θ₂, hθ₂⟩
  have hr01 : r₀ ≠ r₁ := fun h ↦ h01 (congr_arg Subtype.val h)
  have hr12 : r₁ ≠ r₂ := fun h ↦ h12 (congr_arg Subtype.val h)
  have hr02 : r₀ ≠ r₂ := fun h ↦ h02 (congr_arg Subtype.val h)
  have hinj3 : Function.Injective ![r₀, r₁, r₂] := by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      first | rfl | exact False.elim (hr01 hij) | exact False.elim (hr01 hij.symm) |
        exact False.elim (hr12 hij) | exact False.elim (hr12 hij.symm) |
        exact False.elim (hr02 hij) | exact False.elim (hr02 hij.symm)
  have hge3 : 3 ≤ Fintype.card (f.rootSet E) := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective ![r₀, r₁, r₂] hinj3
  have hle3 : Fintype.card (f.rootSet E) ≤ 3 := by
    have hnc := ncard_rootSet_le f E
    rwa [Set.ncard_eq_toFinset_card', Set.toFinset_card, hdeg] at hnc
  have hcard3 : Fintype.card (f.rootSet E) = 3 := le_antisymm hle3 hge3
  -- Step 3: Extract a 3-cycle in the transitive Galois action and lift to `E ≃ₐ[F] E`.
  have : MulAction.IsPretransitive f.Gal (f.rootSet E) := Gal.galAction_isPretransitive f E hf
  have : MulAction.IsPretransitive (Gal.galActionHom f E).range (f.rootSet E) := ⟨fun x y ↦ by
    obtain ⟨ϕ, rfl⟩ := MulAction.exists_smul_eq f.Gal x y
    exact ⟨⟨Gal.galActionHom f E ϕ, ϕ, rfl⟩, rfl⟩⟩
  obtain ⟨g, ⟨ϕ, rfl⟩, hg0, hg1, hg2⟩ :=
    Equiv.Perm.exists_mem_cyclic_of_isPretransitive_of_card_eq_three hcard3
      (Gal.galActionHom f E).range hr01 hr12 hr02
  obtain ⟨σ, rfl⟩ := Gal.restrict_surjective f E ϕ
  refine ⟨σ, ?_, ?_, ?_⟩
  · simpa only [r₀, r₁, Gal.galActionHom_restrict] using congr_arg Subtype.val hg0
  · simpa only [r₁, r₂, Gal.galActionHom_restrict] using congr_arg Subtype.val hg1
  · simpa only [r₂, r₀, Gal.galActionHom_restrict] using congr_arg Subtype.val hg2

end Polynomial

end TransitiveDegreeThreeAndCubics

section EvenPolynomialDiscriminant

namespace Polynomial

/-- Over a field extension $E / F$, $x \in E$ belongs to the root set of $Q(X^2)$ if and only if
$x^2$ belongs to the root set of $Q$. -/
@[simp, grind =]
theorem mem_rootSet_expand_two_iff {F E : Type*} [Field F] [Field E] [Algebra F E]
    {Q : F[X]} {x : E} :
    x ∈ (expand F 2 Q).rootSet E ↔ x ^ 2 ∈ Q.rootSet E := by
  rw [mem_rootSet, mem_rootSet, ne_eq, expand_eq_zero two_pos, ← ne_eq, expand_aeval 2]

/-- The root set of $Q(X^2)$ over a field extension $E / F$ is closed under negation. -/
theorem neg_mem_rootSet_expand_two {F E : Type*} [Field F] [Field E] [Algebra F E]
    {Q : F[X]} {x : E} (hx : x ∈ (expand F 2 Q).rootSet E) :
    -x ∈ (expand F 2 Q).rootSet E := by
  rw [mem_rootSet_expand_two_iff, neg_sq, ← mem_rootSet_expand_two_iff]
  exact hx

/-- The involutive root-negation equivalence $r \mapsto -r$ on the root set of an even polynomial
$Q(X^2) = \mathrm{expand}\, F\, 2\, Q$ in an extension field $E / F$. -/
@[expose] def rootSetNegEquiv {F : Type*} [Field F] (Q : F[X]) (E : Type*) [Field E]
    [Algebra F E] : (expand F 2 Q).rootSet E ≃ (expand F 2 Q).rootSet E where
  toFun r := ⟨-r.1, neg_mem_rootSet_expand_two r.2⟩
  invFun r := ⟨-r.1, neg_mem_rootSet_expand_two r.2⟩
  left_inv r := Subtype.ext (neg_neg r.1)
  right_inv r := Subtype.ext (neg_neg r.1)

/-- Explicit subtype formula for `Polynomial.rootSetNegEquiv`. -/
theorem rootSetNegEquiv_def {F : Type*} [Field F] (Q : F[X]) (E : Type*) [Field E] [Algebra F E]
    (r : (expand F 2 Q).rootSet E) :
    rootSetNegEquiv Q E r = ⟨-r.1, neg_mem_rootSet_expand_two r.2⟩ := rfl

/-- The underlying element of `Polynomial.rootSetNegEquiv Q E r` in `E` is `-r.1`. -/
@[simp, grind =]
theorem coe_rootSetNegEquiv_apply {F : Type*} [Field F] (Q : F[X]) (E : Type*) [Field E]
    [Algebra F E] (r : (expand F 2 Q).rootSet E) :
    (rootSetNegEquiv Q E r : E) = -r.1 := rfl

/-- `Polynomial.rootSetNegEquiv Q E` is its own inverse. -/
@[simp]
theorem rootSetNegEquiv_symm {F : Type*} [Field F] (Q : F[X]) (E : Type*) [Field E] [Algebra F E] :
    (rootSetNegEquiv Q E).symm = rootSetNegEquiv Q E := rfl

/-- Galois equivariance of root negation: every $\phi \in \mathrm{Gal}(Q(X^2))$ commutes with
`Polynomial.rootSetNegEquiv Q E` on `(expand F 2 Q).rootSet E`. -/
theorem galActionHom_commute_rootSetNegEquiv {F E : Type*} [Field F] [Field E] [Algebra F E]
    (Q : F[X]) [Fact (((expand F 2 Q).map (algebraMap F E)).Splits)]
    (ϕ : (expand F 2 Q).Gal) (r : (expand F 2 Q).rootSet E) :
    Gal.galActionHom (expand F 2 Q) E ϕ (rootSetNegEquiv Q E r) =
      rootSetNegEquiv Q E (Gal.galActionHom (expand F 2 Q) E ϕ r) := by
  let q := expand F 2 Q
  let ψ : q.SplittingField →ₐ[F] E := IsScalarTower.toAlgHom F q.SplittingField E
  let α := Gal.rootsEquivRootsAux q E
  have hα : ∀ s : q.rootSet q.SplittingField, (α s : E) = ψ s.1 := fun _ ↦ rfl
  have hneg : α.symm (rootSetNegEquiv Q E r) = rootSetNegEquiv Q q.SplittingField (α.symm r) := by
    apply α.injective
    apply Subtype.ext
    rw [Equiv.apply_symm_apply, hα, coe_rootSetNegEquiv_apply, coe_rootSetNegEquiv_apply,
      map_neg, ← hα, Equiv.apply_symm_apply]
  apply Subtype.ext
  have h1 : (Gal.galActionHom q E ϕ (rootSetNegEquiv Q E r) : E) =
      (α (ϕ • α.symm (rootSetNegEquiv Q E r)) : E) := rfl
  have h2 : (Gal.galActionHom q E ϕ r : E) = (α (ϕ • α.symm r) : E) := rfl
  rw [coe_rootSetNegEquiv_apply]
  change (Gal.galActionHom q E ϕ (rootSetNegEquiv Q E r) : E) = -(Gal.galActionHom q E ϕ r : E)
  rw [h1, h2, hneg, hα, hα]
  change ψ ((ϕ : q.SplittingField ≃ₐ[F] q.SplittingField) (-(α.symm r).1)) =
    -ψ ((ϕ : q.SplittingField ≃ₐ[F] q.SplittingField) (α.symm r).1)
  rw [map_neg, map_neg]

/-- Universal split root-pair discriminant formula over any commutative ring $R$: for
$w : \mathrm{Fin}\, n \to R$ and $Q = \prod_{i < n} (X - w_i^2)$,
$\mathrm{disc}(Q(X^2)) = 4^n (\prod_{i < n} w_i^2)\,\mathrm{disc}(Q)^2$. -/
theorem discr_expand_two_prod_X_sub_C_sq {n : ℕ} {R : Type*} [CommRing R] (w : Fin n → R) :
    (expand R 2 (∏ i : Fin n, (X - C (w i ^ 2)))).discr =
      4 ^ n * (∏ i : Fin n, w i ^ 2) * (∏ i : Fin n, (X - C (w i ^ 2))).discr ^ 2 := by
  nontriviality R
  -- Step 1: Factor `Q(X^2)` into monic linear factors `p₁ * p₂` at `±w_i`.
  let p₁ : R[X] := ∏ i : Fin n, (X - C (w i))
  let p₂ : R[X] := ∏ i : Fin n, (X - C (-w i))
  have hq : expand R 2 (∏ i : Fin n, (X - C (w i ^ 2))) = p₁ * p₂ := by
    simp only [p₁, p₂, map_prod, map_sub, expand_X, expand_C, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp only [map_pow, map_neg, sub_neg_eq_add]
    ring
  have hp₁ : p₁.Monic := monic_prod_X_sub_C w univ
  have hp₂ : p₂.Monic := monic_prod_X_sub_C (fun i ↦ -w i) univ
  -- Step 2: Evaluate `resultant p₁ p₂`, relate `p₂.discr` and `Q.discr` to `p₁.discr`, and finish.
  have hres : p₁.resultant p₂ =
      2 ^ n * (∏ i : Fin n, w i) * ∏ i : Fin n, ∏ j ∈ Ioi i, (w i + w j) ^ 2 := by
    calc p₁.resultant p₂
        = ∏ i : Fin n, (X - C (w i)).resultant p₂ (X - C (w i)).natDegree p₂.natDegree :=
          resultant_prod_left univ (fun i ↦ X - C (w i)) p₂ p₂.natDegree (by simp) le_rfl
      _ = ∏ i : Fin n, ∏ j : Fin n, (w i + w j) := by
          refine Finset.prod_congr rfl fun i _ ↦ ?_
          rw [natDegree_X_sub_C, resultant_X_sub_C_left p₂ p₂.natDegree (w i) le_rfl, eval_prod]
          exact Finset.prod_congr rfl fun j _ ↦ by simp
      _ = ∏ i : Fin n, ((2 * w i) * ∏ j ∈ univ.erase i, (w i + w j)) := by
          refine Finset.prod_congr rfl fun i _ ↦ ?_
          rw [← Finset.mul_prod_erase univ (fun j ↦ w i + w j) (mem_univ i), two_mul]
      _ = 2 ^ n * (∏ i : Fin n, w i) * ∏ i : Fin n, ∏ j ∈ {i}ᶜ, (w i + w j) := by
          simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin,
            Finset.compl_singleton]
      _ = 2 ^ n * (∏ i : Fin n, w i) * ∏ i : Fin n, ∏ j ∈ Ioi i, (w i + w j) ^ 2 := by
          rw [← Finset.prod_prod_Ioi_mul_eq_prod_prod_off_diag fun a b ↦ w b + w a]
          congr 1
          exact Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun j _ ↦ by ring
  have hd₂ : p₂.discr = p₁.discr := by
    simp only [p₁, p₂, discr_prod_X_sub_C]
    exact Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun j _ ↦ by ring
  have hQ : (∏ i : Fin n, (X - C (w i ^ 2))).discr =
      p₁.discr * ∏ i : Fin n, ∏ j ∈ Ioi i, (w i + w j) ^ 2 := by
    simp only [p₁, discr_prod_X_sub_C, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun j _ ↦ by ring
  rw [hq, hp₁.discr_mul hp₂, hd₂, hres, hQ]
  have h24 : ((2 : R) ^ n) ^ 2 = 4 ^ n := by
    rw [← pow_mul, mul_comm, pow_mul]; norm_num
  rw [mul_pow, mul_pow, h24, ← Finset.prod_pow]
  ring

private lemma discr_expand_two_of_monic_field {F : Type*} [Field F] {Q : F[X]} (hQ : Q.Monic) :
    (expand F 2 Q).discr =
      (-1) ^ Q.natDegree * 4 ^ Q.natDegree * Q.eval 0 * Q.discr ^ 2 := by
  -- Step 1: Split `Q` over `AlgebraicClosure F` and take square roots of its roots.
  let E := AlgebraicClosure F
  let φ : F →+* E := algebraMap F E
  have hdeg_map : (Q.map φ).natDegree = Fintype.card (Fin Q.natDegree) := by
    rw [hQ.natDegree_map φ, Fintype.card_fin]
  obtain ⟨u, hu⟩ := (exists_isRootEnumeration_iff_splits hdeg_map).mpr (IsAlgClosed.splits _)
  have hQ_fac : Q.map φ = ∏ i : Fin Q.natDegree, (X - C (u i)) := by
    simpa only [hQ.leadingCoeff, map_one, C_1, one_mul] using hu.map_eq_C_mul_prod_X_sub_C
  choose w hw using fun i : Fin Q.natDegree ↦ IsAlgClosed.exists_pow_nat_eq (u i) two_pos
  have hQ_fac_w : Q.map φ = ∏ i : Fin Q.natDegree, (X - C (w i ^ 2)) := by
    rw [hQ_fac]
    exact Finset.prod_congr rfl fun i _ ↦ by rw [hw i]
  -- Step 2: Express `φ (Q.eval 0)` via `w` and pull back `discr_expand_two_prod_X_sub_C_sq`.
  have heval0 : φ (Q.eval 0) = (-1 : E) ^ Q.natDegree * ∏ i : Fin Q.natDegree, w i ^ 2 := by
    have hmap0 : φ (Q.eval 0) = (Q.map φ).eval 0 := by
      rw [← coeff_zero_eq_eval_zero, ← coeff_zero_eq_eval_zero, coeff_map]
    rw [hmap0, hQ_fac_w, eval_prod]
    calc (∏ i : Fin Q.natDegree, eval 0 (X - C (w i ^ 2)))
      _ = ∏ i : Fin Q.natDegree, ((-1 : E) * w i ^ 2) :=
          Finset.prod_congr rfl fun i _ ↦ by simp
      _ = (-1 : E) ^ Q.natDegree * ∏ i : Fin Q.natDegree, w i ^ 2 := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]
  have hmon_exp : (expand F 2 Q).Monic := (monic_expand_iff two_pos).mpr hQ
  apply φ.injective
  rw [← hmon_exp.discr_map φ, map_expand, hQ_fac_w, discr_expand_two_prod_X_sub_C_sq w,
    ← hQ_fac_w, hQ.discr_map φ]
  simp only [map_mul, map_pow, map_neg, map_one, map_ofNat, heval0]
  have hneg1 : (-1 : E) ^ Q.natDegree * (-1 : E) ^ Q.natDegree = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  calc (4 : E) ^ Q.natDegree * (∏ i : Fin Q.natDegree, w i ^ 2) * (φ Q.discr) ^ 2
    _ = ((-1 : E) ^ Q.natDegree * (-1 : E) ^ Q.natDegree) *
          ((4 : E) ^ Q.natDegree * (∏ i : Fin Q.natDegree, w i ^ 2) * (φ Q.discr) ^ 2) := by
          rw [hneg1, one_mul]
    _ = (-1 : E) ^ Q.natDegree * (4 : E) ^ Q.natDegree *
          ((-1 : E) ^ Q.natDegree * ∏ i : Fin Q.natDegree, w i ^ 2) * (φ Q.discr) ^ 2 := by ring

private lemma eq_X_pow_add_sum_fin_of_monic {R : Type*} [CommSemiring R] {Q : R[X]}
    (hQ : Q.Monic) :
    Q = X ^ Q.natDegree + ∑ k : Fin Q.natDegree, C (Q.coeff k) * X ^ (k : ℕ) := by
  conv_lhs => rw [Q.as_sum_range_C_mul_X_pow, Finset.sum_range_succ, add_comm,
    hQ.coeff_natDegree, C_1, one_mul, ← Fin.sum_univ_eq_sum_range]

namespace Monic

/-- **Universal monic even-polynomial discriminant formula**: over any commutative ring $R$, for
any monic polynomial $Q \in R[X]$ of degree $n = Q.\mathrm{natDegree}$,
$\mathrm{disc}(Q(X^2)) = (-1)^n 4^n Q(0)\,\mathrm{disc}(Q)^2$. -/
theorem discr_expand_two {R : Type*} [CommRing R] {Q : R[X]} (hQ : Q.Monic) :
    (Polynomial.expand R 2 Q).discr =
      (-1) ^ Q.natDegree * 4 ^ Q.natDegree * Q.eval 0 * Q.discr ^ 2 := by
  nontriviality R
  -- Step 1: Define the universal monic degree-`m` polynomial `U` over `D = ℤ[T₀, ..., T_{m-1}]`.
  let m := Q.natDegree
  let D := MvPolynomial (Fin m) ℤ
  let U : D[X] := X ^ m + ∑ k : Fin m, C (MvPolynomial.X k) * X ^ (k : ℕ)
  have hU_lt : (∑ k : Fin m, C (MvPolynomial.X k : D) * X ^ (k : ℕ)).degree < ↑m :=
    degree_sum_fin_lt _
  have hU_lt_X :
      (∑ k : Fin m, C (MvPolynomial.X k : D) * X ^ (k : ℕ)).degree < (X ^ m : D[X]).degree :=
    hU_lt.trans_eq (degree_X_pow m).symm
  have hU_mon : U.Monic := monic_X_pow_add hU_lt
  have hU_deg : U.natDegree = m := by
    rw [natDegree_add_eq_left_of_degree_lt hU_lt_X, natDegree_X_pow]
  have hU_exp_mon : (Polynomial.expand D 2 U).Monic := (monic_expand_iff two_pos).mpr hU_mon
  -- Step 2: Prove the formula for `U` over `D` by embedding into `FractionRing D`.
  have hU_discr : (Polynomial.expand D 2 U).discr =
      (-1 : D) ^ m * 4 ^ m * U.eval 0 * U.discr ^ 2 := by
    let K := FractionRing D
    let ι : D →+* K := algebraMap D K
    apply IsFractionRing.injective D K
    have hUK_mon : (U.map ι).Monic := hU_mon.map ι
    have hUK_deg : (U.map ι).natDegree = m := (hU_mon.natDegree_map ι).trans hU_deg
    have hfield := discr_expand_two_of_monic_field hUK_mon
    rw [hUK_deg, ← map_expand, hU_exp_mon.discr_map ι, hU_mon.discr_map ι] at hfield
    have hev : (U.map ι).eval 0 = ι (U.eval 0) := by
      rw [← coeff_zero_eq_eval_zero, ← coeff_zero_eq_eval_zero, coeff_map]
    rw [hev] at hfield
    simpa only [map_mul, map_pow, map_neg, map_one, map_ofNat] using hfield
  -- Step 3: Specialize `U` to `Q` along the coefficient evaluation homomorphism `ψ : D →+* R`.
  let ψ : D →+* R := MvPolynomial.eval₂Hom (Int.castRingHom R) (fun k : Fin m ↦ Q.coeff k)
  have hU_map : U.map ψ = Q := by
    calc U.map ψ
      _ = X ^ m + ∑ k : Fin m, C (Q.coeff k) * X ^ (k : ℕ) := by
          dsimp only [U]
          rw [Polynomial.map_add, Polynomial.map_pow, map_X, Polynomial.map_sum]
          congr 1
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Polynomial.map_mul, map_C, Polynomial.map_pow, map_X, MvPolynomial.eval₂Hom_X']
      _ = Q := (eq_X_pow_add_sum_fin_of_monic hQ).symm
  calc (Polynomial.expand R 2 Q).discr
    _ = ((Polynomial.expand D 2 U).map ψ).discr := by rw [← hU_map, map_expand]
    _ = ψ (Polynomial.expand D 2 U).discr := hU_exp_mon.discr_map ψ
    _ = ψ ((-1 : D) ^ m * 4 ^ m * U.eval 0 * U.discr ^ 2) := by rw [hU_discr]
    _ = (-1) ^ m * 4 ^ m * Q.eval 0 * Q.discr ^ 2 := by
        have hev : ψ (U.eval 0) = Q.eval 0 := by
          rw [← hU_map, ← coeff_zero_eq_eval_zero, ← coeff_zero_eq_eval_zero, coeff_map]
        simp only [map_mul, map_pow, map_neg, map_one, map_ofNat, hev, ← hU_map, hU_mon.discr_map ψ]

/-- Squareness corollary for monic even polynomials: if $Q \in R[X]$ is monic and
$(-1)^{\deg Q} Q(0)$ is a square in $R$, then $\mathrm{disc}(Q(X^2))$ is a square in $R$. -/
theorem isSquare_discr_expand_two {R : Type*} [CommRing R] {Q : R[X]}
    (hQ : Q.Monic) (h0 : IsSquare ((-1) ^ Q.natDegree * Q.eval 0)) :
    IsSquare (Polynomial.expand R 2 Q).discr := by
  rcases h0 with ⟨c, hc⟩
  refine ⟨2 ^ Q.natDegree * c * Q.discr, ?_⟩
  rw [hQ.discr_expand_two]
  have h4 : (4 : R) ^ Q.natDegree = ((2 : R) ^ Q.natDegree) ^ 2 := by
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
  calc (-1 : R) ^ Q.natDegree * 4 ^ Q.natDegree * Q.eval 0 * Q.discr ^ 2
    _ = (4 : R) ^ Q.natDegree * ((-1) ^ Q.natDegree * Q.eval 0) * Q.discr ^ 2 := by ring
    _ = ((2 : R) ^ Q.natDegree) ^ 2 * (c * c) * Q.discr ^ 2 := by rw [h4, hc]
    _ = (2 ^ Q.natDegree * c * Q.discr) * (2 ^ Q.natDegree * c * Q.discr) := by ring

end Monic

end Polynomial

end EvenPolynomialDiscriminant

section RationalWitnesses

namespace Polynomial

/-- The cubic polynomial $X^3 - 3X + 1 \in \mathbb{Q}[X]$ is irreducible over $\mathbb{Q}$. -/
theorem irreducible_X_pow_three_sub_three_mul_X_add_one :
    Irreducible (X ^ 3 - 3 * X + 1 : ℚ[X]) := by
  have h := Monic.irreducible_map_of_natDegree_eq_three (K := ℚ) (g := (X ^ 3 - 3 * X + 1 : ℤ[X]))
    (by monicity!) (by compute_degree!) fun m hm ↦ by
      have h2 := congrArg (Int.cast : ℤ → ZMod 2) hm
      push_cast [eval_add, eval_sub, eval_pow, eval_X, eval_mul, eval_one, eval_ofNat] at h2
      generalize (m : ZMod 2) = y at h2
      revert y
      decide
  simpa using h

/-- The discriminant of $X^3 - 3X + 1 \in \mathbb{Q}[X]$ equals $81$. -/
theorem discr_X_pow_three_sub_three_mul_X_add_one :
    (X ^ 3 - 3 * X + 1 : ℚ[X]).discr = 81 := by
  rw [discr_of_degree_eq_three (by compute_degree!)]
  simp only [coeff_add, coeff_sub, coeff_X_pow, coeff_X, coeff_one, coeff_ofNat_mul]
  norm_num

/-- The discriminant of $X^3 - 3X + 1 \in \mathbb{Q}[X]$ is a rational square ($81 = 9^2$). -/
theorem isSquare_discr_X_pow_three_sub_three_mul_X_add_one :
    IsSquare (X ^ 3 - 3 * X + 1 : ℚ[X]).discr :=
  discr_X_pow_three_sub_three_mul_X_add_one ▸ ⟨9, by norm_num⟩

/-- In any splitting extension $E / \mathbb{Q}$, the Galois permutation image of
$X^3 - 3X + 1 \in \mathbb{Q}[X]$ equals `alternatingGroup ((X ^ 3 - 3 * X + 1).rootSet E)`. -/
theorem range_galActionHom_X_pow_three_sub_three_mul_X_add_one_eq_alternatingGroup
    (E : Type*) [Field E] [Algebra ℚ E] [DecidableEq E]
    [Fact (((X ^ 3 - 3 * X + 1 : ℚ[X]).map (algebraMap ℚ E)).Splits)] :
    (Gal.galActionHom (X ^ 3 - 3 * X + 1 : ℚ[X]) E).range =
      alternatingGroup ((X ^ 3 - 3 * X + 1 : ℚ[X]).rootSet E) :=
  (Gal.galActionHom_range_eq_alternatingGroup_iff_isSquare_discr (by simp)
    irreducible_X_pow_three_sub_three_mul_X_add_one
    irreducible_X_pow_three_sub_three_mul_X_add_one.separable (by compute_degree!)).mpr
      isSquare_discr_X_pow_three_sub_three_mul_X_add_one

/-- Expanding $X^2 + X + 1 \in \mathbb{Q}[X]$ by degree $2$ yields $X^4 + X^2 + 1$. -/
theorem expand_two_X_sq_add_X_add_one :
    expand ℚ 2 (X ^ 2 + X + 1 : ℚ[X]) = X ^ 4 + X ^ 2 + 1 := by
  simp only [map_add, map_pow, expand_X, map_one]
  ring

/-- The discriminant of the even quartic $X^4 + X^2 + 1 \in \mathbb{Q}[X]$ equals $144$. -/
theorem discr_X_pow_four_add_X_sq_add_one :
    (X ^ 4 + X ^ 2 + 1 : ℚ[X]).discr = 144 := by
  have hmon : (X ^ 2 + X + 1 : ℚ[X]).Monic := by monicity!
  have hdeg : (X ^ 2 + X + 1 : ℚ[X]).natDegree = 2 := by compute_degree!
  have hdiscr2 : (X ^ 2 + X + 1 : ℚ[X]).discr = -3 := by
    rw [discr_of_degree_eq_two (by compute_degree!)]
    simp only [coeff_add, coeff_X_pow, coeff_X, coeff_one]
    norm_num
  rw [← expand_two_X_sq_add_X_add_one, hmon.discr_expand_two, hdeg, hdiscr2]
  simp only [eval_add, eval_pow, eval_X, eval_one]
  norm_num

/-- The discriminant of $X^4 + X^2 + 1 \in \mathbb{Q}[X]$ is a rational square ($144 = 12^2$). -/
theorem isSquare_discr_X_pow_four_add_X_sq_add_one :
    IsSquare (X ^ 4 + X ^ 2 + 1 : ℚ[X]).discr := by
  have hmon : (X ^ 2 + X + 1 : ℚ[X]).Monic := by monicity!
  have hdeg : (X ^ 2 + X + 1 : ℚ[X]).natDegree = 2 := by compute_degree!
  rw [← expand_two_X_sq_add_X_add_one]
  refine hmon.isSquare_discr_expand_two ?_
  rw [hdeg]
  simp only [eval_add, eval_pow, eval_X, eval_one]
  exact ⟨1, by norm_num⟩

end Polynomial

end RationalWitnesses

end
