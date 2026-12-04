module

public import Mathlib.Data.ZMod.QuotientRing
public import TauCeti.RepresentationTheory.Homological.TateCohomology.LowDegree
public import TauCeti.RepresentationTheory.Homological.TateCohomology.Periodic
public import TauCeti.RepresentationTheory.LinearCharacter.Basic

import Mathlib.LinearAlgebra.FreeModule.PID
import TauCeti.RepresentationTheory.Homological.TateCohomology.Permutation.Basic

/-!
# Order-Two Permutation Rigidity and the Integral Sign Lattice

Reiner's order-two permutation decomposition for finite free integral representations of groups of
cardinality `2` and the rank-`1` non-acyclic sign lattice over `Multiplicative (ZMod 2)`.

* Every finite free integral representation `M` of a finite group `G` of cardinality `2` with
  `ker M.ρ.norm ≤ Coinvariants.ker M.ρ` (equivalently `IsZero (tateCohomology M (-1))` or
  `IsZero (groupCohomology M 1)`) is `G`-equivariantly isomorphic to a finite permutation lattice
  `Rep.ofMulAction ℤ G X` (`Rep.exists_finite_mulAction_iso_of_card_two`,
  `Rep.exists_finite_mulAction_iso_of_card_two_of_isZero_negOne`,
  `Rep.nonempty_mulAction_iso_tfae_of_card_two`).
* By contrast, the rank-`1` sign lattice `Rep.orderTwoSignLattice` over `Multiplicative (ZMod 2)`
  has `Ĥ⁻¹` and `H¹` canonically isomorphic to `ZMod 2`, so neither cohomology group vanishes.

## Main declarations

* `Rep.exists_finite_mulAction_iso_of_card_two`: Reiner's order-two permutation decomposition under
  `ker M.ρ.norm ≤ Representation.Coinvariants.ker M.ρ`.
* `Rep.exists_finite_mulAction_iso_of_card_two_of_isZero_negOne`: cohomological form of Reiner's
  theorem under `IsZero (tateCohomology M (-1))`.
* `Rep.isZero_tateCohomology_negOne_iff_isZero_groupCohomology_one_of_card_two`: equivalence of
  `IsZero (tateCohomology M (-1))` and `IsZero (groupCohomology M 1)` for `Nat.card G = 2`.
* `Rep.nonempty_mulAction_iso_tfae_of_card_two`: four-way equivalence (`List.TFAE`) between
  permutation isomorphism, `Ĥ⁻¹ = 0`, `H¹ = 0`, and `ker norm ≤ Coinvariants.ker` over order-`2`
  groups.
* `Rep.orderTwoSignCharacter`, `Rep.orderTwoSignLattice`: rank-`1` sign lattice over
  `Multiplicative (ZMod 2)`.
* `Rep.tateCohomologyNegOneOrderTwoSignEquiv`, `Rep.groupCohomologyOneOrderTwoSignEquiv`,
  `Rep.not_isZero_tateCohomology_negOne_orderTwoSign`,
  `Rep.not_isZero_groupCohomology_one_orderTwoSign`: computation `Ĥ⁻¹ ≃ₗ[ℤ] ZMod 2` and
  `H¹ ≃ₗ[ℤ] ZMod 2` and non-vanishing on `Rep.orderTwoSignLattice`.
-/

public section

open CategoryTheory Limits Module LinearMap

namespace Rep

section OrderTwoRigidity

universe u

private lemma exists_orderTwo_elem {G : Type*} [Group G] [Finite G] (hG : Nat.card G = 2) :
    ∃ x : G, x ≠ 1 ∧ x * x = 1 ∧ ∀ g : G, g = 1 ∨ g = x := by
  classical
  cases nonempty_fintype G
  have hcard : Fintype.card G = 2 := Nat.card_eq_fintype_card.symm.trans hG
  have : Nontrivial G := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨x, hx⟩ := exists_ne (1 : G)
  have huniv : ({(1 : G), x} : Finset G) = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [Finset.card_insert_of_notMem (by simp [hx.symm]), Finset.card_singleton, hcard]
  have hmem : ∀ g : G, g = 1 ∨ g = x := fun g ↦ by
    have : g ∈ ({(1 : G), x} : Finset G) := huniv ▸ Finset.mem_univ g
    simpa using this
  have hsq : x * x = 1 := by
    rcases hmem (x * x) with h | h
    · exact h
    · exact absurd (mul_left_cancel (h.trans (mul_one x).symm)) hx
  exact ⟨x, hx, hsq, hmem⟩

private lemma linearIndependent_int_of_sum_eq_two_smul {s : ℕ} {M : Type*} [AddCommGroup M]
    [Module.IsTorsionFree ℤ M] {u : Fin s → M}
    (hmod2 : ∀ (a : Fin s → ℤ) (m₀ : M), ∑ i, a i • u i = (2 : ℤ) • m₀ → ∀ i, (2 : ℤ) ∣ a i) :
    LinearIndependent ℤ u := by
  rw [Fintype.linearIndependent_iff]
  intro a ha
  by_contra! hne
  obtain ⟨j₀, hj₀⟩ := hne
  let g : ℕ := Finset.univ.gcd fun i ↦ (a i).natAbs
  have hg0 : g ≠ 0 := fun hg0 ↦
    hj₀ (Int.natAbs_eq_zero.mp (Finset.gcd_eq_zero_iff.mp hg0 j₀ (Finset.mem_univ j₀)))
  choose b hb using fun i ↦
    Int.natCast_dvd.mpr (Finset.gcd_dvd (s := Finset.univ) (f := fun k ↦ (a k).natAbs)
      (Finset.mem_univ i))
  have hb_sum : ∑ i, b i • u i = 0 := by
    apply smul_right_injective M (Nat.cast_ne_zero.mpr hg0 : (g : ℤ) ≠ 0)
    dsimp only
    rw [smul_zero, Finset.smul_sum]
    exact (Finset.sum_congr rfl fun i _ ↦ by rw [← mul_smul, ← hb i]).trans ha
  have hb_even : ∀ i, (2 : ℤ) ∣ b i := hmod2 b 0 (by rw [hb_sum, smul_zero])
  have hg2 : 2 * g ∣ g := Finset.dvd_gcd fun i _ ↦ by
    obtain ⟨k, hk⟩ := hb_even i
    exact Int.natCast_dvd.mp ⟨k, by push_cast; rw [hb i, hk]; ring⟩
  exact absurd (Nat.le_of_dvd (Nat.pos_of_ne_zero hg0) hg2) (by omega)

private lemma mod2_dvd_of_involution_lifts {V : Type*} [AddCommGroup V] (τ : V →ₗ[ℤ] V)
    (hτ : ∀ x, τ (τ x) = x) {s : ℕ} (bM₀ : Basis (Fin s) ℤ (ker (LinearMap.id + τ)))
    (e₀ : Fin s → V) (he₀ : ∀ i, τ (e₀ i) - e₀ i = (bM₀ i : V))
    (u₀ : Fin s → ker (τ - LinearMap.id)) (hu₀ : ∀ i, (u₀ i : V) = e₀ i + τ (e₀ i))
    (a : Fin s → ℤ) (m₀ : ker (τ - LinearMap.id))
    (hsum : ∑ i, a i • u₀ i = (2 : ℤ) • m₀) (j : Fin s) : (2 : ℤ) ∣ a j := by
  let M_minus : Submodule ℤ V := ker (LinearMap.id + τ)
  have hrange_le : ∀ x, (τ - LinearMap.id : V →ₗ[ℤ] V) x ∈ M_minus := fun x ↦ by
    change (LinearMap.id + τ : V →ₗ[ℤ] V) ((τ - LinearMap.id : V →ₗ[ℤ] V) x) = 0
    simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.id_apply, map_sub, hτ]; abel
  let δ : V →ₗ[ℤ] M_minus := (τ - LinearMap.id).codRestrict M_minus hrange_le
  let w : V := (m₀ : V) - ∑ i, a i • e₀ i
  have hm₀_τ : τ (m₀ : V) = (m₀ : V) := sub_eq_zero.mp m₀.2
  have hw_mem : w ∈ M_minus := by
    change w + τ w = 0
    have hsumV : ∑ i, a i • (e₀ i + τ (e₀ i)) = (2 : ℤ) • (m₀ : V) := by
      simpa [hu₀] using congrArg Subtype.val hsum
    have hsumV' : ∑ i, a i • e₀ i + ∑ i, a i • τ (e₀ i) = (m₀ : V) + (m₀ : V) := by
      rw [← Finset.sum_add_distrib]; simp_rw [← smul_add]; rw [hsumV, two_smul]
    have hτw : τ w = (m₀ : V) - ∑ i, a i • τ (e₀ i) := by
      simp only [w, map_sub, map_sum, map_smul, hm₀_τ]
    have hident : ∀ x s₁ s₂ : V, x - s₁ + (x - s₂) = (x + x) - (s₁ + s₂) := fun _ _ _ ↦ by abel
    rw [hτw, show w = (m₀ : V) - ∑ i, a i • e₀ i from rfl, hident, hsumV', sub_self]
  have hδw1 : δ w = -(2 : ℤ) • ⟨w, hw_mem⟩ := by
    apply Subtype.ext
    have hw0 : w + τ w = 0 := hw_mem
    have hwτ : τ w = -w := eq_neg_iff_add_eq_zero.mpr (by rwa [add_comm])
    have hcoe1 : ((δ w : M_minus) : V) = τ w - w := rfl
    have hcoe2 : ((-(2 : ℤ) • (⟨w, hw_mem⟩ : M_minus) : M_minus) : V) = -(2 : ℤ) • w := rfl
    rw [hcoe1, hcoe2, hwτ, neg_smul, two_smul]; abel
  have hδw2 : δ w = -∑ i, a i • bM₀ i := by
    have hδm₀ : δ (m₀ : V) = 0 := Subtype.ext m₀.2
    have hδe₀ : ∀ i, δ (e₀ i) = bM₀ i := fun i ↦ Subtype.ext (he₀ i)
    simp only [w, map_sub, map_sum, map_smul, hδm₀, hδe₀, zero_sub]
  have heq : ∑ i, a i • bM₀ i = (2 : ℤ) • ⟨w, hw_mem⟩ := by
    have h := hδw2.symm.trans hδw1; rw [neg_smul] at h; exact neg_inj.mp h
  refine ⟨bM₀.coord j ⟨w, hw_mem⟩, ?_⟩
  have hrepr := congrArg (bM₀.coord j) heq
  simp only [map_sum, map_smul, Basis.coord_apply, Basis.repr_self, smul_eq_mul,
    Finsupp.single_apply] at hrepr
  simpa [mul_comm] using hrepr

private theorem reiner_involution_decomp {V : Type*} [AddCommGroup V]
    [Module.Free ℤ V] [Module.Finite ℤ V] (τ : V →ₗ[ℤ] V) (hτ : ∀ x, τ (τ x) = x)
    (hsurj : ker (LinearMap.id + τ) ≤ range (τ - LinearMap.id)) :
    ∃ (r t : ℕ) (f : Fin r ↪ Fin t) (e : Fin r → V)
      (bP : Basis (Fin t) ℤ (ker (τ - LinearMap.id)))
      (bM : Basis (Fin r) ℤ (ker (LinearMap.id + τ))),
      (∀ j, τ (e j) - e j = (bM j : V)) ∧
      (∀ j, e j + τ (e j) = (bP (f j) : V)) := by
  let bV := Module.Free.chooseBasis ℤ V
  let M_plus : Submodule ℤ V := ker (τ - LinearMap.id)
  let M_minus : Submodule ℤ V := ker (LinearMap.id + τ)
  obtain ⟨t, bP₀⟩ := M_plus.basisOfPid bV
  obtain ⟨s, bM₀⟩ := M_minus.basisOfPid bV
  have hrange_le : ∀ x, (τ - LinearMap.id : V →ₗ[ℤ] V) x ∈ M_minus := fun x ↦ by
    change (LinearMap.id + τ : V →ₗ[ℤ] V) ((τ - LinearMap.id : V →ₗ[ℤ] V) x) = 0
    simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.id_apply, map_sub, hτ]; abel
  let δ : V →ₗ[ℤ] M_minus := (τ - LinearMap.id).codRestrict M_minus hrange_le
  choose e₀ he₀ using fun i ↦ show ∃ x, δ x = bM₀ i from
    let ⟨x, hx⟩ := hsurj (bM₀ i).2; ⟨x, Subtype.ext hx⟩
  have hu₀_mem : ∀ i, e₀ i + τ (e₀ i) ∈ M_plus := fun i ↦ by
    change (τ - LinearMap.id : V →ₗ[ℤ] V) (e₀ i + τ (e₀ i)) = 0
    simp only [LinearMap.sub_apply, LinearMap.id_apply, map_add, hτ]; abel
  let u₀ : Fin s → M_plus := fun i ↦ ⟨e₀ i + τ (e₀ i), hu₀_mem i⟩
  have hmod2 : ∀ (a : Fin s → ℤ) (m₀ : M_plus),
      ∑ i, a i • u₀ i = (2 : ℤ) • m₀ → ∀ i, (2 : ℤ) ∣ a i :=
    mod2_dvd_of_involution_lifts τ hτ bM₀ e₀ (fun i ↦ congrArg Subtype.val (he₀ i)) u₀
      (fun _ ↦ rfl)
  have hu₀_indep : LinearIndependent ℤ u₀ := linearIndependent_int_of_sum_eq_two_smul hmod2
  let N : Submodule ℤ M_plus := Submodule.span ℤ (Set.range u₀)
  let bu : Basis (Fin s) ℤ N := Basis.span hu₀_indep
  obtain ⟨r, snf⟩ := N.smithNormalForm bP₀
  let E : N →ₗ[ℤ] V := bu.constr ℤ e₀
  have hE_sum : (LinearMap.id + τ) ∘ₗ E = M_plus.subtype ∘ₗ N.subtype := bu.ext fun i ↦ by
    have hEbu : E (bu i) = e₀ i := bu.constr_basis ℤ e₀ i
    have hbu : ((bu i : N) : M_plus) = u₀ i :=
      congrArg Subtype.val (Basis.span_apply hu₀_indep i)
    simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.id_apply, hEbu,
      Submodule.coe_subtype, hbu, u₀]
  let ψ : N ≃ₗ[ℤ] M_minus := bu.equiv bM₀ (Equiv.refl (Fin s))
  have hE_δ : δ ∘ₗ E = ψ.toLinearMap := bu.ext fun i ↦ by simp [E, ψ, he₀]
  let e₁ : Fin r → V := fun j ↦ E (snf.bN j)
  let bM : Basis (Fin r) ℤ M_minus := snf.bN.map ψ
  have he₁_plus : ∀ j, e₁ j + τ (e₁ j) = snf.a j • (snf.bM (snf.f j) : V) := fun j ↦ by
    simpa [e₁, snf.snf] using LinearMap.congr_fun hE_sum (snf.bN j)
  have he₁_minus : ∀ j, δ (e₁ j) = bM j := fun j ↦ by
    simpa [e₁, bM] using LinearMap.congr_fun hE_δ (snf.bN j)
  have ha_odd : ∀ j, Odd (snf.a j) := fun j ↦ by
    rw [← Int.not_even_iff_odd, even_iff_two_dvd]; rintro ⟨k, hk⟩
    let c : Fin s → ℤ := fun i ↦ bu.repr (snf.bN j) i
    have hc_eq : snf.bN j = ∑ i, c i • bu i := (bu.sum_repr (snf.bN j)).symm
    have hc_u : ∑ i, c i • u₀ i = (2 : ℤ) • (k • snf.bM (snf.f j)) := by
      have hcoe : (∑ i, c i • u₀ i : M_plus) = ((∑ i, c i • bu i : N) : M_plus) := by
        push_cast; refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [show (bu i : M_plus) = u₀ i from congrArg Subtype.val (Basis.span_apply hu₀_indep i)]
      rw [hcoe, ← hc_eq, snf.snf j, hk, mul_smul]
    choose c' hc' using hmod2 c _ hc_u
    have hbN_two : snf.bN j = (2 : ℤ) • ∑ i, c' i • bu i := by
      rw [hc_eq, Finset.smul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by rw [hc' i, mul_smul]
    have h1 := congrArg (snf.bN.coord j) hbN_two
    simp only [Basis.coord_apply, Basis.repr_self, Finsupp.single_eq_same, map_smul,
      smul_eq_mul] at h1
    omega
  choose q hq using ha_odd
  let e' : Fin r → V := fun j ↦ e₁ j - q j • (snf.bM (snf.f j) : V)
  refine ⟨r, t, snf.f, e', snf.bM, bM, fun j ↦ ?_, fun j ↦ ?_⟩
  · have hδP : δ (snf.bM (snf.f j) : V) = 0 := Subtype.ext (snf.bM (snf.f j)).2
    exact congrArg Subtype.val (show δ (e' j) = bM j by simp [e', he₁_minus, hδP])
  · have hτP : τ (snf.bM (snf.f j) : V) = (snf.bM (snf.f j) : V) :=
      sub_eq_zero.mp (snf.bM (snf.f j)).2
    calc e' j + τ (e' j)
        = (e₁ j + τ (e₁ j)) - (2 * q j) • (snf.bM (snf.f j) : V) := by
          simp only [e', map_sub, map_smul, hτP, mul_smul, two_smul]; abel
      _ = (snf.bM (snf.f j) : V) := by
          rw [he₁_plus j, hq j, add_smul, one_smul, add_sub_cancel_left]

private lemma reiner_perm_basis_linearIndependent {G : Type u} {V : Type*} [Group G] [Finite G]
    [AddCommGroup V] (ρ : Representation ℤ G V) {s : G} (hs : s ≠ 1) (hsq : s * s = 1)
    (hmem : ∀ g : G, g = 1 ∨ g = s) {r t : ℕ} (f : Fin r ↪ Fin t) (e : Fin r → V)
    (bP : Basis (Fin t) ℤ (ker (ρ s - LinearMap.id)))
    (bM : Basis (Fin r) ℤ (ker (LinearMap.id + ρ s)))
    (he_sub : ∀ j, ρ s (e j) - e j = (bM j : V))
    (he_add : ∀ j, e j + ρ s (e j) = (bP (f j) : V)) :
    let X : Type u := (Fin r × G) ⊕ ULift.{u} {k : Fin t // k ∉ Set.range f}
    let φ : X → V := fun x ↦ match x with
      | Sum.inl (j, h) => ρ h (e j)
      | Sum.inr k => (bP k.down.1 : V)
    LinearIndependent ℤ φ := by
  classical
  cases nonempty_fintype G
  intro X φ
  have huniv : (Finset.univ : Finset G) = {(1 : G), s} := by
    ext g; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    exact hmem g
  have h1not : (1 : G) ∉ ({s} : Finset G) := Finset.notMem_singleton.mpr hs.symm
  have hτ : ∀ x, ρ s (ρ s x) = x := fun x ↦ by
    change (ρ s * ρ s) x = x; rw [← map_mul, hsq, map_one, one_apply_eq_self]
  have hrange_le : ∀ x, (ρ s - LinearMap.id : V →ₗ[ℤ] V) x ∈ ker (LinearMap.id + ρ s) := fun x ↦ by
    change (LinearMap.id + ρ s : V →ₗ[ℤ] V) ((ρ s - LinearMap.id : V →ₗ[ℤ] V) x) = 0
    simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.id_apply, map_sub, hτ]; abel
  let δ : V →ₗ[ℤ] ker (LinearMap.id + ρ s) := (ρ s - LinearMap.id).codRestrict _ hrange_le
  have hδ_e : ∀ j, δ (e j) = bM j := fun j ↦ Subtype.ext (he_sub j)
  have hδ_τe : ∀ j, δ (ρ s (e j)) = -bM j := fun j ↦ Subtype.ext <| by
    change ρ s (ρ s (e j)) - ρ s (e j) = -(bM j : V); rw [hτ, ← he_sub j]; abel
  have hδ_bP : ∀ i, δ (bP i : V) = 0 := fun i ↦ Subtype.ext (bP i).2
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hc_split : ∑ j : Fin r, (c (.inl (j, 1)) • e j + c (.inl (j, s)) • ρ s (e j)) +
      ∑ k : ULift.{u} {k : Fin t // k ∉ Set.range f}, c (.inr k) • (bP k.down.1 : V) = 0 := by
    rw [← hc, Fintype.sum_sum_type, Fintype.sum_prod_type]
    congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [huniv, Finset.sum_insert h1not, Finset.sum_singleton]; simp [φ]
  have hδ_sum : ∑ j : Fin r, (c (.inl (j, 1)) - c (.inl (j, s))) • bM j = 0 := by
    have h := congrArg δ hc_split
    simp only [map_add, map_sum, map_smul, hδ_e, hδ_τe, hδ_bP, smul_neg, smul_zero,
      Finset.sum_const_zero, add_zero, map_zero] at h
    exact (Finset.sum_congr rfl fun j _ ↦ by rw [sub_smul, sub_eq_add_neg]).trans h
  have hc_eq : ∀ j, c (.inl (j, 1)) = c (.inl (j, s)) := fun j ↦ by
    have := Fintype.linearIndependent_iff.mp bM.linearIndependent _ hδ_sum j; omega
  have hP_sum : ∑ j : Fin r, c (.inl (j, 1)) • bP (f j) +
      ∑ k : ULift.{u} {k : Fin t // k ∉ Set.range f}, c (.inr k) • bP k.down.1 = 0 := by
    apply Subtype.coe_injective; push_cast; rw [← hc_split]; congr 1
    exact Finset.sum_congr rfl fun j _ ↦ by rw [← hc_eq j, ← smul_add, he_add j]
  have hcoord : ∀ i : Fin t, bP.coord i (∑ j : Fin r, c (.inl (j, 1)) • bP (f j) +
      ∑ k : ULift.{u} {k : Fin t // k ∉ Set.range f}, c (.inr k) • bP k.down.1) = 0 :=
    fun i ↦ by rw [hP_sum, map_zero]
  have hc1 : ∀ j, c (.inl (j, 1)) = 0 := fun j₀ ↦ by
    have h := hcoord (f j₀)
    simp only [map_add, map_sum, map_smul, Basis.coord_apply, Basis.repr_self, smul_eq_mul,
      Finsupp.single_apply, f.injective.eq_iff, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h
    have h2 : ∑ x : ULift.{u} {k : Fin t // k ∉ Set.range f},
        (if x.down.1 = f j₀ then c (.inr x) else 0) = 0 :=
      Finset.sum_eq_zero fun x _ ↦ by
        simp [show x.down.1 ≠ f j₀ from fun heq ↦ x.down.2 ⟨j₀, heq.symm⟩]
    omega
  have hcr : ∀ k : ULift.{u} {k : Fin t // k ∉ Set.range f}, c (.inr k) = 0 := fun k₀ ↦ by
    have h := hcoord k₀.down.1
    simp only [map_add, map_sum, map_smul, Basis.coord_apply, Basis.repr_self, smul_eq_mul,
      Finsupp.single_apply] at h
    have h1 : ∑ x : Fin r, c (.inl (x, 1)) * (if f x = k₀.down.1 then (1 : ℤ) else 0) = 0 :=
      Finset.sum_eq_zero fun x _ ↦ by simp [hc1 x]
    rw [h1, zero_add] at h
    rw [Finset.sum_eq_single k₀ (fun x _ hx ↦ ?_) (by simp)] at h
    · simpa using h
    · simp [show x.down.1 ≠ k₀.down.1 from fun heq ↦ hx (ULift.ext (Subtype.ext heq))]
  rintro (⟨j, g⟩ | k)
  · rcases hmem g with rfl | rfl
    · exact hc1 j
    · rw [← hc_eq j, hc1 j]
  · exact hcr k

private theorem exists_finite_mulAction_equiv_of_card_two_int {G : Type u} {V : Type*}
    [Group G] [Fintype G] [AddCommGroup V] [Module.Free ℤ V] [Module.Finite ℤ V]
    (ρ : Representation ℤ G V) (hG : Nat.card G = 2)
    (hker : ker ρ.norm ≤ Representation.Coinvariants.ker ρ) :
    ∃ (X : Type u) (_ : Fintype X) (_ : MulAction G X),
      Nonempty (ρ.Equiv (Representation.ofMulAction ℤ G X)) := by
  classical
  rcases exists_orderTwo_elem hG with ⟨s, hs, hsq, hmem⟩
  have hzpow : ∀ g : G, g ∈ Subgroup.zpowers s := fun g ↦ by
    cases hmem g with
    | inl hg => rw [hg]; exact Subgroup.one_mem _
    | inr hg => rw [hg]; exact Subgroup.mem_zpowers s
  have huniv : (Finset.univ : Finset G) = {(1 : G), s} := by
    ext g; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    exact hmem g
  have hnorm : ρ.norm = LinearMap.id + ρ s := by
    have hsum : ∑ g : G, ρ g = ρ 1 + ρ s := by
      rw [huniv, Finset.sum_insert (Finset.notMem_singleton.mpr hs.symm), Finset.sum_singleton]
    change ∑ g : G, ρ g = LinearMap.id + ρ s; rw [hsum, map_one]; rfl
  have hτ : ∀ x, ρ s (ρ s x) = x := fun x ↦ by
    change (ρ s * ρ s) x = x; rw [← map_mul, hsq, map_one, one_apply_eq_self]
  have hsurj : ker (LinearMap.id + ρ s) ≤ range (ρ s - LinearMap.id) := by
    rwa [← hnorm, ← Representation.FiniteCyclicGroup.coinvariantsKer_eq_range ρ s hzpow]
  obtain ⟨r, t, f, e, bP, bM, he_sub, he_add⟩ := reiner_involution_decomp (ρ s) hτ hsurj
  let X : Type u := (Fin r × G) ⊕ ULift.{u} {k : Fin t // k ∉ Set.range f}
  let instAct : MulAction G X :=
    { smul g x := match x with
        | Sum.inl (j, h) => Sum.inl (j, g * h)
        | Sum.inr k => Sum.inr k
      one_smul x := by
        rcases x with ⟨j, h⟩ | _
        · change Sum.inl (j, 1 * h) = Sum.inl (j, h); rw [one_mul]
        · rfl
      mul_smul g₁ g₂ x := by
        rcases x with ⟨j, h⟩ | _
        · change Sum.inl (j, g₁ * g₂ * h) = Sum.inl (j, g₁ * (g₂ * h)); rw [mul_assoc]
        · rfl }
  let φ : X → V := fun x ↦ match x with
    | Sum.inl (j, h) => ρ h (e j)
    | Sum.inr k => (bP k.down.1 : V)
  have hφ_indep : LinearIndependent ℤ φ :=
    reiner_perm_basis_linearIndependent ρ hs hsq hmem f e bP bM he_sub he_add
  have hrange_le : ∀ x, (ρ s - LinearMap.id : V →ₗ[ℤ] V) x ∈ ker (LinearMap.id + ρ s) := fun x ↦ by
    change (LinearMap.id + ρ s : V →ₗ[ℤ] V) ((ρ s - LinearMap.id : V →ₗ[ℤ] V) x) = 0
    simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.id_apply, map_sub, hτ]; abel
  let δ : V →ₗ[ℤ] ker (LinearMap.id + ρ s) := (ρ s - LinearMap.id).codRestrict _ hrange_le
  have hφ_span : Submodule.span ℤ (Set.range φ) = ⊤ := by
    rw [eq_top_iff]; intro v _
    let S := Submodule.span ℤ (Set.range φ)
    have he_mem : ∀ j, e j ∈ S := fun j ↦ Submodule.subset_span ⟨.inl (j, 1), by simp [φ]⟩
    have hbP_mem : ∀ i : Fin t, (bP i : V) ∈ S := fun i ↦ by
      by_cases hi : i ∈ Set.range f
      · obtain ⟨j, rfl⟩ := hi; rw [← he_add j]
        exact S.add_mem (he_mem j) (Submodule.subset_span ⟨.inl (j, s), rfl⟩)
      · exact Submodule.subset_span ⟨.inr ⟨⟨i, hi⟩⟩, rfl⟩
    have hMplus_le : ker (ρ s - LinearMap.id) ≤ S := fun x hx ↦ by
      have hxV := congrArg Subtype.val (bP.sum_repr ⟨x, hx⟩).symm
      simp only [Submodule.coe_sum, SetLike.val_smul] at hxV
      rw [hxV]; exact S.sum_mem fun i _ ↦ S.smul_mem _ (hbP_mem i)
    let d : Fin r → ℤ := fun j ↦ bM.repr (δ v) j
    have hv_ker : v - ∑ j, d j • e j ∈ ker (ρ s - LinearMap.id) :=
      congrArg Subtype.val (show δ (v - ∑ j, d j • e j) = 0 by
        have hδ_e : ∀ j, δ (e j) = bM j := fun j ↦ Subtype.ext (he_sub j)
        simp only [map_sub, map_sum, map_smul, hδ_e, d, Basis.sum_repr, sub_self])
    rw [← sub_add_cancel v (∑ j, d j • e j)]
    exact S.add_mem (hMplus_le hv_ker) (S.sum_mem fun j _ ↦ S.smul_mem _ (he_mem j))
  let bV_perm : Basis X ℤ V := Basis.mk hφ_indep hφ_span.ge
  let eLin : MonoidAlgebra ℤ X ≃ₗ[ℤ] V := (MonoidAlgebra.basis X ℤ).equiv bV_perm (Equiv.refl X)
  have hb : ∀ y : X, eLin (MonoidAlgebra.single y 1) = bV_perm y := fun y ↦
    (MonoidAlgebra.basis X ℤ).equiv_apply y bV_perm (Equiv.refl X)
  have hequiv : ∀ g : G, eLin.toLinearMap ∘ₗ Representation.ofMulAction ℤ G X g =
      ρ g ∘ₗ eLin.toLinearMap := fun g ↦ (MonoidAlgebra.basis X ℤ).ext fun x ↦ by
    change eLin (Representation.ofMulAction ℤ G X g (MonoidAlgebra.single x 1)) =
      ρ g (eLin (MonoidAlgebra.single x 1))
    rw [Representation.ofMulAction_single, hb, hb]; simp only [bV_perm, Basis.coe_mk]
    rcases x with ⟨j, h⟩ | k
    · change ρ (g * h) (e j) = ρ g (ρ h (e j)); rw [map_mul, mul_apply_eq_comp]
    · rcases hmem g with rfl | rfl
      · simp
      · exact (sub_eq_zero.mp (bP k.down.1).2).symm
  exact ⟨X, inferInstance, instAct, ⟨(Representation.Equiv.mk eLin hequiv).symm⟩⟩

/-- **Reiner's order-two permutation decomposition (norm-kernel form).** Let `G` be a finite
group of cardinality `2` and `M` a finitely generated free `ℤ`-linear representation of `G`. If
`ker M.ρ.norm ≤ Coinvariants.ker M.ρ`, then there exist a finite `G`-set `X` and a
`G`-equivariant isomorphism `M ≅ Rep.ofMulAction ℤ G X`. -/
theorem exists_finite_mulAction_iso_of_card_two {G : Type u} [Group G] [Fintype G]
    (M : Rep.{u} ℤ G) [Module.Free ℤ M] [Module.Finite ℤ M] (hG : Nat.card G = 2)
    (hker : ker M.ρ.norm ≤ Representation.Coinvariants.ker M.ρ) :
    ∃ (X : Type u) (_ : Fintype X) (_ : MulAction G X),
      Nonempty (M ≅ Rep.ofMulAction ℤ G X) := by
  rcases M with @⟨V, hV1, hV2, ρ⟩
  have hm : hV2 = AddCommGroup.toIntModule V := Subsingleton.elim _ _
  subst hm
  obtain ⟨X, hXfin, hXact, ⟨e⟩⟩ := exists_finite_mulAction_equiv_of_card_two_int ρ hG hker
  exact ⟨X, hXfin, hXact, ⟨Rep.mkIso e⟩⟩

/-- **Reiner's order-two permutation decomposition (`Ĥ⁻¹`-vanishing form).** Let `G` be a
finite group of cardinality `2` and `M` a finitely generated free `ℤ`-linear representation of
`G`. If `IsZero (tateCohomology M (-1))`, then there exist a finite `G`-set `X` and a
`G`-equivariant isomorphism `M ≅ Rep.ofMulAction ℤ G X`. -/
theorem exists_finite_mulAction_iso_of_card_two_of_isZero_negOne {G : Type} [Group G] [Fintype G]
    (M : Rep.{0} ℤ G) [Module.Free ℤ M] [Module.Finite ℤ M] (hG : Nat.card G = 2)
    (hzero : IsZero (tateCohomology M (-1))) :
    ∃ (X : Type) (_ : Fintype X) (_ : MulAction G X),
      Nonempty (M ≅ Rep.ofMulAction ℤ G X) := by
  refine exists_finite_mulAction_iso_of_card_two M hG fun x hx ↦ ?_
  have hsub : Subsingleton (tateCohomology M (-1)) :=
    ModuleCat.isZero_iff_subsingleton.mp hzero
  have hπ : TauCeti.TateCohomology.HNegOneπ M ⟨x, hx⟩ = 0 := Subsingleton.elim _ _
  exact (TauCeti.TateCohomology.HNegOneπ_eq_zero_iff ⟨x, hx⟩).mp hπ

/-- On any finite group `G` of cardinality `2`, two-periodicity of Tate cohomology identifies
vanishing of `tateCohomology M (-1)` with vanishing of `groupCohomology M 1`. -/
theorem isZero_tateCohomology_negOne_iff_isZero_groupCohomology_one_of_card_two
    {G : Type} [Group G] [Fintype G] (M : Rep.{0} ℤ G) (hG : Nat.card G = 2) :
    IsZero (tateCohomology M (-1)) ↔ IsZero (groupCohomology M 1) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : IsCyclic G := isCyclic_of_prime_card hG
  let e : tateCohomology M (-1) ≅ groupCohomology M 1 :=
    Rep.FiniteCyclicGroup.periodicIso M (-1) 1 (by decide) ≪≫
      (TateCohomology.isoGroupCohomology 1).app M
  exact ⟨fun h ↦ h.of_iso e.symm, fun h ↦ h.of_iso e⟩

/-- **Reiner's equivalence over cyclic groups of order two.** For a finite group `G` of cardinality
`2` and a finitely generated free `ℤ`-linear representation `M` of `G`, the following conditions
are equivalent:
1. `M` is `G`-equivariantly isomorphic to `Rep.ofMulAction ℤ G X` for some finite `G`-set `X`;
2. `IsZero (tateCohomology M (-1))`;
3. `IsZero (groupCohomology M 1)`;
4. `ker M.ρ.norm ≤ Coinvariants.ker M.ρ`. -/
theorem nonempty_mulAction_iso_tfae_of_card_two {G : Type} [Group G] [Fintype G]
    (M : Rep.{0} ℤ G) [Module.Free ℤ M] [Module.Finite ℤ M] (hG : Nat.card G = 2) :
    List.TFAE
      [∃ (X : Type) (_ : Fintype X) (_ : MulAction G X),
         Nonempty (M ≅ Rep.ofMulAction ℤ G X),
       IsZero (tateCohomology M (-1)),
       IsZero (groupCohomology M 1),
       ker M.ρ.norm ≤ Representation.Coinvariants.ker M.ρ] := by
  tfae_have 1 → 2 := by
    rintro ⟨X, hXfin, hXact, ⟨e⟩⟩
    have hsub : Subsingleton (tateCohomology (Rep.ofMulAction ℤ G X) (-1)) :=
      TauCeti.TateCohomology.subsingleton_tateCohomology_negOne_ofMulAction
    have hzero : IsZero (tateCohomology (Rep.ofMulAction ℤ G X) (-1)) :=
      (ModuleCat.isZero_of_iff_subsingleton (R := ℤ)).mpr hsub
    exact hzero.of_iso ((tateCohomologyFunctor (-1)).mapIso e)
  tfae_have 2 ↔ 3 := isZero_tateCohomology_negOne_iff_isZero_groupCohomology_one_of_card_two M hG
  tfae_have 2 → 4 := by
    intro hzero x hx
    have hsub : Subsingleton (tateCohomology M (-1)) :=
      ModuleCat.isZero_iff_subsingleton.mp hzero
    have hπ : TauCeti.TateCohomology.HNegOneπ M ⟨x, hx⟩ = 0 := Subsingleton.elim _ _
    exact (TauCeti.TateCohomology.HNegOneπ_eq_zero_iff ⟨x, hx⟩).mp hπ
  tfae_have 4 → 1 := exists_finite_mulAction_iso_of_card_two M hG
  tfae_finish

end OrderTwoRigidity

section OrderTwoSignLattice

/-- The nontrivial multiplicative sign character `Multiplicative (ZMod 2) →* ℤˣ` sending `1` to
`1` and the generator `ofAdd 1` to `-1`. -/
def orderTwoSignCharacter : Multiplicative (ZMod 2) →* ℤˣ where
  toFun g := if g.toAdd = 0 then 1 else -1
  map_one' := rfl
  map_mul' g h := by
    have hz : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
    rw [toAdd_mul]
    rcases hz g.toAdd with ha | ha <;> rcases hz h.toAdd with hb | hb <;> rw [ha, hb] <;> decide

/-- Unfolded formula for `orderTwoSignCharacter`. -/
theorem orderTwoSignCharacter_def (g : Multiplicative (ZMod 2)) :
    orderTwoSignCharacter g = if g.toAdd = 0 then 1 else -1 := by
  rw [orderTwoSignCharacter]; rfl

/-- Evaluation of `orderTwoSignCharacter` on `Multiplicative.ofAdd a`. -/
@[simp, grind =]
theorem orderTwoSignCharacter_ofAdd (a : ZMod 2) :
    orderTwoSignCharacter (Multiplicative.ofAdd a) = if a = 0 then 1 else -1 :=
  orderTwoSignCharacter_def (Multiplicative.ofAdd a)

/-- The rank-`1` integral sign lattice `ℤ_-` over `Multiplicative (ZMod 2)`, on which the
generator acts by `-1`. -/
noncomputable abbrev orderTwoSignLattice : Rep.{0} ℤ (Multiplicative (ZMod 2)) :=
  Rep.of (Representation.ofLinearCharacter orderTwoSignCharacter)

/-- Unfolded definition of `orderTwoSignLattice`. -/
theorem orderTwoSignLattice_def :
    orderTwoSignLattice = Rep.of (Representation.ofLinearCharacter orderTwoSignCharacter) := rfl

/-- The integral sign lattice `orderTwoSignLattice` has `ℤ`-rank `1`. -/
@[grind =]
theorem finrank_orderTwoSignLattice : Module.finrank ℤ orderTwoSignLattice = 1 :=
  Module.finrank_self ℤ

/-- On `orderTwoSignLattice`, the group norm vanishes identically, so `ker norm = ⊤`. -/
@[simp]
theorem ker_norm_orderTwoSignLattice :
    ker orderTwoSignLattice.ρ.norm = ⊤ := by
  rw [eq_top_iff]; intro (x : ℤ) _; rw [mem_ker]
  have huniv : (Finset.univ : Finset (Multiplicative (ZMod 2))) =
      {1, Multiplicative.ofAdd 1} := by decide
  have h1not : (1 : Multiplicative (ZMod 2)) ∉ ({Multiplicative.ofAdd 1} : Finset _) := by decide
  have hsum : ∑ g : Multiplicative (ZMod 2), orderTwoSignLattice.ρ g =
      orderTwoSignLattice.ρ 1 + orderTwoSignLattice.ρ (Multiplicative.ofAdd 1) := by
    rw [huniv, Finset.sum_insert h1not, Finset.sum_singleton]
  change (∑ g : Multiplicative (ZMod 2), orderTwoSignLattice.ρ g) x = 0
  rw [hsum, LinearMap.add_apply]
  change Representation.ofLinearCharacter orderTwoSignCharacter 1 x +
    Representation.ofLinearCharacter orderTwoSignCharacter (Multiplicative.ofAdd 1) x = 0
  rw [Representation.ofLinearCharacter_apply, Representation.ofLinearCharacter_apply,
    map_one, orderTwoSignCharacter_ofAdd]
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  simp [h10]

/-- On `orderTwoSignLattice`, the augmentation submodule `Coinvariants.ker` equals `2ℤ`. -/
theorem coinvariantsKer_orderTwoSignLattice :
    Representation.Coinvariants.ker orderTwoSignLattice.ρ = Ideal.span {(2 : ℤ)} := by
  have hzpow : ∀ g : Multiplicative (ZMod 2),
      g ∈ Subgroup.zpowers (Multiplicative.ofAdd (1 : ZMod 2)) := fun g ↦ by
    have hg : g = 1 ∨ g = Multiplicative.ofAdd 1 := by
      have hz : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
      rw [← ofAdd_toAdd g]
      rcases hz g.toAdd with ha | ha <;> rw [ha] <;> simp
    rcases hg with rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, zpow_one _⟩
  rw [Representation.FiniteCyclicGroup.coinvariantsKer_eq_range
    (Representation.ofLinearCharacter orderTwoSignCharacter)
    (Multiplicative.ofAdd (1 : ZMod 2)) hzpow]
  ext (n : ℤ); rw [LinearMap.mem_range, Ideal.mem_span_singleton]
  change (∃ y : ℤ,
    Representation.ofLinearCharacter orderTwoSignCharacter (Multiplicative.ofAdd 1) y - y = n) ↔
    2 ∣ n
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  simp only [Representation.ofLinearCharacter_apply, orderTwoSignCharacter_ofAdd,
    ite_eq_right_iff.mpr fun h ↦ absurd h h10, Units.val_neg, Units.val_one, neg_one_mul]
  exact ⟨fun ⟨y, hy⟩ ↦ ⟨-y, by omega⟩, fun ⟨k, hk⟩ ↦ ⟨-k, by omega⟩⟩

/-- Degree-`-1` Tate cohomology of `orderTwoSignLattice` is canonically isomorphic to `ZMod 2`. -/
noncomputable def tateCohomologyNegOneOrderTwoSignEquiv :
    tateCohomology orderTwoSignLattice (-1) ≃ₗ[ℤ] ZMod 2 := by
  let eTop : ker orderTwoSignLattice.ρ.norm ≃ₗ[ℤ] ℤ :=
    LinearEquiv.ofTop _ ker_norm_orderTwoSignLattice
  let twoZ : Submodule ℤ ℤ := Ideal.span {(2 : ℤ)}
  have hsub : (Representation.Coinvariants.ker orderTwoSignLattice.ρ).submoduleOf
      (ker orderTwoSignLattice.ρ.norm) = twoZ.comap eTop.toLinearMap := by
    ext x
    change (x : ℤ) ∈ Representation.Coinvariants.ker orderTwoSignLattice.ρ ↔
      (x : ℤ) ∈ Ideal.span {(2 : ℤ)}
    rw [coinvariantsKer_orderTwoSignLattice]
  exact (TauCeti.TateCohomology.HNegOneIsoNormKernelQuotient orderTwoSignLattice).toLinearEquiv
    ≪≫ₗ Submodule.quotEquivOfEq _ _ hsub
    ≪≫ₗ Submodule.Quotient.equiv _ _ eTop
      (Submodule.map_comap_eq_of_surjective eTop.surjective twoZ)
    ≪≫ₗ (Int.quotientSpanNatEquivZMod 2).toIntLinearEquiv

private lemma isCyclic_multiplicative_zmod_two : IsCyclic (Multiplicative (ZMod 2)) :=
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  isCyclic_of_prime_card (p := 2) (by simp)

/-- Degree-`1` group cohomology of `orderTwoSignLattice` is isomorphic to `ZMod 2`. -/
noncomputable def groupCohomologyOneOrderTwoSignEquiv :
    groupCohomology orderTwoSignLattice 1 ≃ₗ[ℤ] ZMod 2 :=
  have := isCyclic_multiplicative_zmod_two
  let ePer := Rep.FiniteCyclicGroup.periodicIso orderTwoSignLattice 1 (-1) (by decide)
  ((TateCohomology.isoGroupCohomology 1).app orderTwoSignLattice).symm.toLinearEquiv
    ≪≫ₗ ePer.toLinearEquiv
    ≪≫ₗ tateCohomologyNegOneOrderTwoSignEquiv

/-- `Ĥ⁻¹(C₂, ℤ_-)` is nontrivial (hence `ℤ_-` is not flasque). -/
theorem not_isZero_tateCohomology_negOne_orderTwoSign :
    ¬ IsZero (tateCohomology orderTwoSignLattice (-1)) := fun hzero ↦ by
  have : Subsingleton (tateCohomology orderTwoSignLattice (-1)) :=
    ModuleCat.isZero_iff_subsingleton.mp hzero
  have : Subsingleton (ZMod 2) :=
    tateCohomologyNegOneOrderTwoSignEquiv.symm.injective.subsingleton
  exact false_of_nontrivial_of_subsingleton (ZMod 2)

/-- `H¹(C₂, ℤ_-)` is nontrivial (hence `ℤ_-` is not coflasque). -/
theorem not_isZero_groupCohomology_one_orderTwoSign :
    ¬ IsZero (groupCohomology orderTwoSignLattice 1) := fun hzero ↦ by
  have : Subsingleton (groupCohomology orderTwoSignLattice 1) :=
    ModuleCat.isZero_iff_subsingleton.mp hzero
  have : Subsingleton (ZMod 2) :=
    groupCohomologyOneOrderTwoSignEquiv.symm.injective.subsingleton
  exact false_of_nontrivial_of_subsingleton (ZMod 2)

end OrderTwoSignLattice

end Rep
