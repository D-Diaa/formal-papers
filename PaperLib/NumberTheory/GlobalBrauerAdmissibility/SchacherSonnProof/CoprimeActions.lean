module

public import PaperLib.NumberTheory.GlobalBrauerAdmissibility.SchacherSonnProof.GroupStructure
public import Mathlib.GroupTheory.SpecificGroups.Quaternion

import PaperLib.GroupTheory.FiniteAbelian.InvariantFactors
import PaperLib.GroupTheory.PGroup.CyclicMaximal
import PaperLib.GroupTheory.PGroup.Frattini
import PaperLib.GroupTheory.PGroup.NormalAbelian
import PaperLib.GroupTheory.SpecificGroups.Dihedral
import PaperLib.GroupTheory.SpecificGroups.Quaternion
import PaperLib.GroupTheory.SpecificGroups.Semidihedral

/-!
# Coprime Automorphism Splitting and Metacyclic $2$-Group Classification

This module provides:
1. Subquotient transport helpers for $\Gamma$-invariant subgroups and quotients, plus
   `teichmullerUnitHom` and `coprime_abelian_metacyclic_cases` (splitting a commutative metacyclic
   $p$-group along any $\Gamma$-invariant hyperplane).
2. `two_metacyclic_nontrivial_coprime_cases`, classifying finite metacyclic $2$-groups admitting
   a nontrivial coprime automorphism action as either homocyclic `(ZMod (2 ^ k))²` ($k \ge 1$) or
   `QuaternionGroup 2` ($Q_8$).

## Main declarations
- `TauCeti.Algebra.SchacherSonnProof.teichmullerUnitHom`
- `TauCeti.Algebra.SchacherSonnProof.coprime_abelian_metacyclic_cases`
- `TauCeti.Algebra.SchacherSonnProof.two_metacyclic_nontrivial_coprime_cases`
-/

public section

open scoped commutatorElement Pointwise

namespace TauCeti.Algebra.SchacherSonnProof

/-! ### 1. Coprime automorphisms of cyclic $p$-groups and subquotient transport -/

/-- Every finite metacyclic $p$-group has generator rank at most $2$. -/
lemma rank_le_two_of_metacyclic_pGroup {P : Type*} [Group P] [Finite P] {p : ℕ}
    (hp : p.Prime) (hP : IsPGroup p P) [Group.IsMetacyclic P] : Group.rank P ≤ 2 := by
  have _ : Fact p.Prime := ⟨hp⟩
  have hdvd : Nat.card (P ⧸ frattini P) ∣ p ^ 2 :=
    Group.IsMetacyclic.natCard_dvd_sq_of_pow_prime_eq_one hp hP.quotient_frattini_pow_eq_one
  rw [hP.natCard_quotient_frattini_eq_pow_rank] at hdvd
  exact (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp hdvd

/-- For a cyclic group `C` of prime-power order `p ^ m`, `Nat.card (MulAut C)` divides
`p ^ m * (p - 1)`. -/
lemma card_mulAut_cyclic_prime_pow_dvd {p m : ℕ} (hp : p.Prime) {C : Type*} [Group C]
    [Finite C] [IsCyclic C] (hm : Nat.card C = p ^ m) :
    Nat.card (MulAut C) ∣ p ^ m * (p - 1) := by
  let _ : CommGroup C := IsCyclic.commGroup
  rcases eq_zero_or_pos m with rfl | hm_pos
  · rw [pow_zero] at hm
    have _ : Subsingleton C := (Nat.card_eq_one_iff_unique.mp hm).1
    have _ : Subsingleton (MulAut C) := ⟨fun _ _ ↦ MulEquiv.ext fun _ ↦ Subsingleton.elim _ _⟩
    rw [Nat.card_unique]
    exact one_dvd _
  · let _ : Fintype C := Fintype.ofFinite C
    let _ : Fintype (MulAut C) := Fintype.ofFinite (MulAut C)
    have htot : Nat.card (MulAut C) = Nat.totient (p ^ m) := by rw [IsCyclic.card_mulAut, hm]
    rw [htot, Nat.totient_prime_pow hp hm_pos]
    exact mul_dvd_mul_right (Nat.pow_dvd_pow p (Nat.sub_le m 1)) (p - 1)

/-- Every odd-order group action on a finite cyclic $2$-group is trivial. -/
lemma trivial_action_on_cyclic_two_group {Γ C : Type*} [Group Γ] [Group C]
    [Finite C] [IsCyclic C] (hC : IsPGroup 2 C)
    (ψ : Γ →* MulAut C) (hcop : Nat.Coprime (Nat.card Γ) 2) :
    ∀ γ : Γ, ψ γ = 1 := by
  have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨m, hm⟩ := IsPGroup.iff_card.mp hC
  have hdvd_aut : Nat.card (MulAut C) ∣ 2 ^ m := by
    simpa using card_mulAut_cyclic_prime_pow_dvd Nat.prime_two hm
  intro γ
  have hdvd1 : orderOf (ψ γ) ∣ Nat.card Γ :=
    (orderOf_map_dvd ψ γ).trans (orderOf_dvd_natCard γ)
  have hdvd2 : orderOf (ψ γ) ∣ 2 ^ m :=
    (orderOf_dvd_natCard (ψ γ)).trans hdvd_aut
  exact orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes (hcop.pow_right m) hdvd1 hdvd2)

/-- Induced action of a group `Γ` on a `Γ`-invariant subgroup `H ≤ P`. -/
@[expose] noncomputable def invariantSubgroupAut {P Γ : Type*} [Group P] [Group Γ]
    (φ : Γ →* MulAut P) (H : Subgroup P)
    (hH : ∀ γ : Γ, H.map (φ γ).toMonoidHom = H) : Γ →* MulAut H where
  toFun γ := ((φ γ).subgroupMap H).trans (MulEquiv.subgroupCongr (hH γ))
  map_one' := by ext x; change φ 1 x.1 = x.1; rw [map_one, MulAut.one_apply]
  map_mul' γ₁ γ₂ := by
    ext x; change φ (γ₁ * γ₂) x.1 = φ γ₁ (φ γ₂ x.1); rw [map_mul, MulAut.mul_apply]

/-- Coercion of `invariantSubgroupAut` agrees with the ambient action on `P`. -/
@[simp]
lemma coe_invariantSubgroupAut_apply {P Γ : Type*} [Group P] [Group Γ]
    (φ : Γ →* MulAut P) (H : Subgroup P)
    (hH : ∀ γ : Γ, H.map (φ γ).toMonoidHom = H) (γ : Γ) (x : H) :
    (invariantSubgroupAut φ H hH γ x : P) = φ γ x.1 :=
  rfl

/-- Induced action of a group `Γ` on the quotient `P ⧸ N` by a `Γ`-invariant normal subgroup. -/
@[expose] noncomputable def invariantQuotientAut {P Γ : Type*} [Group P] [Group Γ]
    (φ : Γ →* MulAut P) (N : Subgroup P) [N.Normal]
    (hN : ∀ γ : Γ, N.map (φ γ).toMonoidHom = N) : Γ →* MulAut (P ⧸ N) where
  toFun γ := QuotientGroup.congr N N (φ γ) (hN γ)
  map_one' := MulEquiv.ext fun q ↦ by
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective N q
    exact (QuotientGroup.congr_mk N N (φ 1) (hN 1) x).trans (by rw [map_one]; rfl)
  map_mul' γ₁ γ₂ := by
    refine MulEquiv.ext fun q ↦ ?_
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective N q
    change QuotientGroup.congr N N (φ (γ₁ * γ₂)) (hN (γ₁ * γ₂)) (QuotientGroup.mk x) =
      QuotientGroup.congr N N (φ γ₁) (hN γ₁) (QuotientGroup.congr N N (φ γ₂) (hN γ₂)
        (QuotientGroup.mk x))
    rw [QuotientGroup.congr_mk N N (φ (γ₁ * γ₂)) (hN (γ₁ * γ₂)) x,
      QuotientGroup.congr_mk N N (φ γ₂) (hN γ₂) x,
      QuotientGroup.congr_mk N N (φ γ₁) (hN γ₁) (φ γ₂ x), map_mul, MulAut.mul_apply]

/-- Evaluation of `invariantQuotientAut` on a coset representative `(x : P ⧸ N)`. -/
@[simp]
lemma invariantQuotientAut_mk {P Γ : Type*} [Group P] [Group Γ]
    (φ : Γ →* MulAut P) (N : Subgroup P) [N.Normal]
    (hN : ∀ γ : Γ, N.map (φ γ).toMonoidHom = N) (γ : Γ) (x : P) :
    invariantQuotientAut φ N hN γ (x : P ⧸ N) = (φ γ x : P ⧸ N) :=
  rfl

/-- Every characteristic subgroup `N ≤ P` is mapped onto itself by any automorphism
`α : MulAut P`. -/
lemma characteristic_map_eq {P : Type*} [Group P] (N : Subgroup P)
    [hchar : N.Characteristic] (α : MulAut P) : N.map α.toMonoidHom = N := by
  ext y; rw [Subgroup.mem_map]
  refine ⟨?_, fun hy ↦ ⟨α.symm y, ?_, α.apply_symm_apply y⟩⟩
  · rintro ⟨x, hx, rfl⟩
    exact (SetLike.ext_iff.mp (hchar.fixed α.symm) (α x)).mp
      (by simpa [Subgroup.mem_comap] using hx)
  · exact Subgroup.mem_comap.mp ((SetLike.ext_iff.mp (hchar.fixed α.symm) y).mpr hy)

/-- A coprime automorphism of a finite $p$-group acting trivially on an invariant normal subgroup
`N` and on `P ⧸ N` is the identity. -/
lemma eq_one_of_coprime_trivial_on_normal_and_quotient {P Γ : Type*} [Group P] [Group Γ]
    [Finite P] {p : ℕ} (hp : p.Prime) (hP : IsPGroup p P)
    (φ : Γ →* MulAut P) (N : Subgroup P) [N.Normal]
    (hN : ∀ γ : Γ, N.map (φ γ).toMonoidHom = N)
    {γ : Γ} (hcop : (orderOf (φ γ)).Coprime p)
    (hN_triv : invariantSubgroupAut φ N hN γ = 1)
    (hQ_triv : invariantQuotientAut φ N hN γ = 1) : φ γ = 1 := by
  have _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨m, hm⟩ := IsPGroup.iff_card.mp (hP.to_subgroup N)
  have hpow : φ γ ^ (p ^ m) = 1 := by
    ext x
    have hx_bar : (φ γ x : P ⧸ N) = (x : P ⧸ N) :=
      (invariantQuotientAut_mk φ N hN γ x).symm.trans (DFunLike.congr_fun hQ_triv (x : P ⧸ N))
    have hd_mem : x⁻¹ * φ γ x ∈ N := by
      rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_mul, QuotientGroup.mk_inv, hx_bar,
        inv_mul_cancel]
    let d : P := x⁻¹ * φ γ x
    have hd_fix : φ γ d = d := by
      simpa only [coe_invariantSubgroupAut_apply, MulAut.one_apply] using
        congrArg Subtype.val (DFunLike.congr_fun hN_triv (⟨d, hd_mem⟩ : N))
    have hxd : φ γ x = x * d := by simp [d]
    have hiter : ∀ t : ℕ, (φ γ ^ t) x = x * d ^ t := fun t ↦ by
      induction t with
      | zero => simp
      | succ t ih => rw [pow_succ', MulAut.mul_apply, ih, map_mul, map_pow, hd_fix, hxd,
          mul_assoc, ← pow_succ']
    have hd_pow : (⟨d, hd_mem⟩ : N) ^ (p ^ m) = 1 := hm ▸ pow_card_eq_one'
    have hd_pow_val : d ^ (p ^ m) = 1 := by simpa using congrArg Subtype.val hd_pow
    rw [hiter (p ^ m), hd_pow_val, mul_one, MulAut.one_apply]
  exact orderOf_eq_one_iff.mp
    ((hcop.pow_right m).eq_one_of_dvd (orderOf_dvd_of_pow_eq_one hpow))

/-! ### 2. Teichmüller averaging and general `(ZMod (p ^ a) × ZMod (p ^ b))` splitting -/

/-- Canonical Teichmüller-type multiplicative lift `(ZMod p)ˣ →* (ZMod (p ^ a))ˣ` sending a residue
unit `u` to the `(p ^ (a - 1))`-th power of any integer lift. -/
noncomputable def teichmullerUnitHom {p a : ℕ} (hp : p.Prime) (ha : 1 ≤ a) :
    (ZMod p)ˣ →* (ZMod (p ^ a))ˣ := by
  have _ : Fact p.Prime := ⟨hp⟩
  have _ : NeZero (p ^ a) := ⟨(pow_pos hp.pos a).ne'⟩
  have hdvd : p ∣ p ^ a := dvd_pow_self p (by omega)
  let πu : (ZMod (p ^ a))ˣ →* (ZMod p)ˣ := Units.map (ZMod.castHom hdvd (ZMod p)).toMonoidHom
  let liftRaw : (ZMod p)ˣ → (ZMod (p ^ a))ˣ := fun u ↦
    ZMod.unitOfCoprime u.val.val ((ZMod.val_coe_unit_coprime u).pow_right a)
  have hπ_lift : ∀ u : (ZMod p)ˣ, πu (liftRaw u) = u := fun u ↦ by ext; simp [πu, liftRaw]
  have hsurj : Function.Surjective πu := fun u ↦ ⟨liftRaw u, hπ_lift u⟩
  have hcard_ker : Nat.card πu.ker = p ^ (a - 1) := by
    have hmul := Subgroup.card_mul_index πu.ker
    rw [Subgroup.index_ker, MonoidHom.range_eq_top.mpr hsurj, Subgroup.card_top,
      Nat.card_eq_fintype_card (α := (ZMod p)ˣ), ZMod.card_units_eq_totient, Nat.totient_prime hp,
      Nat.card_eq_fintype_card (α := (ZMod (p ^ a))ˣ), ZMod.card_units_eq_totient,
      Nat.totient_prime_pow hp (by omega)] at hmul
    exact Nat.eq_of_mul_eq_mul_right (Nat.sub_pos_of_lt hp.one_lt) hmul
  have huniq : ∀ x y : (ZMod (p ^ a))ˣ, πu x = πu y → x ^ (p ^ (a - 1)) = y ^ (p ^ (a - 1)) := by
    intro x y hxy
    have hmem : x * y⁻¹ ∈ πu.ker := by simp [MonoidHom.mem_ker, hxy]
    have hpow : (⟨x * y⁻¹, hmem⟩ : πu.ker) ^ (p ^ (a - 1)) = 1 := hcard_ker ▸ pow_card_eq_one'
    have hval : (x * y⁻¹) ^ (p ^ (a - 1)) = 1 := congrArg Subtype.val hpow
    rwa [mul_pow, inv_pow, mul_inv_eq_one] at hval
  exact
    { toFun := fun u ↦ liftRaw u ^ (p ^ (a - 1))
      map_one' := by simpa only [one_pow] using huniq _ 1 ((hπ_lift 1).trans (map_one πu).symm)
      map_mul' := fun u v ↦ by
        rw [← mul_pow]
        exact huniq _ _ ((hπ_lift (u * v)).trans (by rw [map_mul, hπ_lift u, hπ_lift v])) }

/-- Reducing `teichmullerUnitHom hp ha u` modulo `p` recovers the unit `u`. -/
lemma cast_teichmullerUnitHom {p a : ℕ} (hp : p.Prime) (ha : 1 ≤ a) (u : (ZMod p)ˣ) :
    ZMod.castHom (dvd_pow_self p (by omega : a ≠ 0)) (ZMod p)
      (teichmullerUnitHom hp ha u : ZMod (p ^ a)) = (u : ZMod p) := by
  have _ : Fact p.Prime := ⟨hp⟩
  have _ : NeZero (p ^ a) := ⟨(pow_pos hp.pos a).ne'⟩
  have hdvd : p ∣ p ^ a := dvd_pow_self p (by omega)
  let πu : (ZMod (p ^ a))ˣ →* (ZMod p)ˣ := Units.map (ZMod.castHom hdvd (ZMod p)).toMonoidHom
  suffices h : πu (teichmullerUnitHom hp ha u) = u from congrArg Units.val h
  change πu (ZMod.unitOfCoprime u.val.val ((ZMod.val_coe_unit_coprime u).pow_right a) ^
    (p ^ (a - 1))) = u
  rw [map_pow]
  have h1 : πu (ZMod.unitOfCoprime u.val.val ((ZMod.val_coe_unit_coprime u).pow_right a)) = u := by
    ext; simp [πu]
  rw [h1]
  have hupow : ∀ k : ℕ, u ^ (p ^ k) = u := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, pow_mul, ih]; ext; simp [ZMod.pow_card]
  exact hupow (a - 1)

/-- Splits a finite commutative metacyclic $p$-group `P ≃ (ZMod (p ^ a) × ZMod (p ^ b))`
(`1 ≤ b ≤ a`) along a `Γ`-invariant hyperplane `ker q` into `Γ`-invariant cyclic factors
`A = ⟨a₀⟩` (`q (eP a₀).toAdd = 1`, `|A| = p ^ a`) and `B`. -/
lemma split_by_invariant_hyperplane {P Γ : Type*} [Group P] [Group Γ]
    [Finite P] [Finite Γ] {p a b : ℕ} (hp : p.Prime) (hP : IsPGroup p P)
    [Group.IsMetacyclic P] (hb1 : 1 ≤ b) (hba : b ≤ a)
    (eP : P ≃* Multiplicative (ZMod (p ^ a) × ZMod (p ^ b)))
    (φ : Γ →* MulAut P) (hcop : Nat.Coprime (Nat.card Γ) p)
    (q : (ZMod (p ^ a) × ZMod (p ^ b)) →+ ZMod p)
    (v₀ : ZMod (p ^ a) × ZMod (p ^ b)) (hqv₀ : q v₀ = 1)
    (hba_or_q : b = a ∨ q (0, 1) = 0)
    (hker_inv : ∀ (γ : Γ) (m : ZMod (p ^ a) × ZMod (p ^ b)),
      q m = 0 → q ((eP (φ γ (eP.symm (Multiplicative.ofAdd m)))).toAdd) = 0) :
    ∃ (a₀ : P) (A B : Subgroup P) (χ : Γ →* (ZMod p)ˣ),
      A = Subgroup.zpowers a₀ ∧ Nat.card A = p ^ a ∧ q (eP a₀).toAdd = 1 ∧
      (∀ γ : Γ, φ γ a₀ = a₀ ^ (teichmullerUnitHom hp (le_trans hb1 hba) (χ γ) : ZMod (p ^ a)).val) ∧
      IsCyclic A ∧ IsCyclic B ∧
      (∀ γ : Γ, A.map (φ γ).toMonoidHom = A) ∧
      (∀ γ : Γ, B.map (φ γ).toMonoidHom = B) ∧ A ⊓ B = ⊥ ∧ A ⊔ B = ⊤ := by
  have _ : Fact p.Prime := ⟨hp⟩
  let M := ZMod (p ^ a) × ZMod (p ^ b)
  have ha1 : 1 ≤ a := le_trans hb1 hba
  have _ : NeZero (p ^ a) := ⟨(pow_pos hp.pos a).ne'⟩
  have _ : NeZero (p ^ b) := ⟨(pow_pos hp.pos b).ne'⟩
  have _ : Fintype Γ := Fintype.ofFinite Γ
  have hpa_zero : ∀ m : M, (p ^ a) • m = 0 := by
    rintro ⟨z₁, z₂⟩
    obtain ⟨c, hc⟩ := Nat.pow_dvd_pow p hba
    have hz₁ : (p ^ a) • z₁ = 0 := by simp [nsmul_eq_mul]
    have hz₂ : (p ^ a) • z₂ = 0 := by rw [nsmul_eq_mul, hc]; simp
    exact Prod.ext hz₁ hz₂
  have hmod_smul : ∀ (k : ℕ) (m : M), (k % p ^ a) • m = k • m := fun k m ↦ by
    have hdiv : k = (k / p ^ a) * p ^ a + k % p ^ a := by
      rw [mul_comm]; exact (Nat.div_add_mod k (p ^ a)).symm
    conv_rhs => rw [hdiv, add_nsmul, mul_nsmul', hpa_zero, nsmul_zero, zero_add]
  let αAut (γ : Γ) : AddAut M := MulEquiv.toAdditive (eP.symm.trans ((φ γ).trans eP))
  have hα_one (m : M) : αAut 1 m = m := by
    change (eP (φ 1 (eP.symm (Multiplicative.ofAdd m)))).toAdd = m; simp
  have hα_mul (γ₁ γ₂ : Γ) (m : M) : αAut (γ₁ * γ₂) m = αAut γ₁ (αAut γ₂ m) := by
    change (eP (φ (γ₁ * γ₂) (eP.symm (Multiplicative.ofAdd m)))).toAdd =
      (eP (φ γ₁ (eP.symm (eP (φ γ₂ (eP.symm (Multiplicative.ofAdd m))))))).toAdd
    simp [map_mul]
  have hdvd_pa : p ∣ p ^ a := dvd_pow_self p (by omega)
  have hq_smul : ∀ (r : ZMod (p ^ a)) (m : M),
      q (r.val • m) = ZMod.castHom hdvd_pa (ZMod p) r * q m := fun r m ↦ by
    rw [map_nsmul, nsmul_eq_mul, ← ZMod.natCast_zmod_val r, map_natCast, ZMod.natCast_zmod_val]
  have hq_α : ∀ (γ : Γ) (m : M), q (αAut γ m) = q (αAut γ v₀) * q m := fun γ m ↦ by
    have hm0 : q (m - (q m).val • v₀) = 0 := by
      rw [map_sub, map_nsmul, nsmul_eq_mul, ZMod.natCast_zmod_val, hqv₀, mul_one, sub_self]
    have hm2 : q (αAut γ m - (q m).val • αAut γ v₀) = 0 := by
      rw [← map_nsmul, ← map_sub]; exact hker_inv γ _ hm0
    rw [map_sub, map_nsmul, nsmul_eq_mul, ZMod.natCast_zmod_val, sub_eq_zero] at hm2
    rw [hm2, mul_comm]
  let χ : Γ →* (ZMod p)ˣ :=
    { toFun := fun γ ↦ Units.mkOfMulEqOne (q (αAut γ v₀)) (q (αAut γ⁻¹ v₀)) (by
        have h1 : αAut γ (αAut γ⁻¹ v₀) = v₀ := by rw [← hα_mul, mul_inv_cancel, hα_one]
        have h2 := hq_α γ (αAut γ⁻¹ v₀); rw [h1, hqv₀] at h2; exact h2.symm)
      map_one' := by ext; change q (αAut 1 v₀) = 1; rw [hα_one, hqv₀]
      map_mul' := fun γ₁ γ₂ ↦ by
        ext; change q (αAut (γ₁ * γ₂) v₀) = q (αAut γ₁ v₀) * q (αAut γ₂ v₀)
        rw [hα_mul, hq_α, mul_comm] }
  let τ : Γ →* (ZMod (p ^ a))ˣ := (teichmullerUnitHom hp ha1).comp χ
  have hcast_τ : ∀ γ : Γ, ZMod.castHom hdvd_pa (ZMod p) (τ γ : ZMod (p ^ a)) = χ γ := fun γ ↦
    cast_teichmullerUnitHom hp ha1 (χ γ)
  let uΓ : (ZMod (p ^ a))ˣ := ZMod.unitOfCoprime (Nat.card Γ) (hcop.pow_right a)
  let x₁ : M :=
    (↑uΓ⁻¹ : ZMod (p ^ a)).val • ∑ γ : Γ, (↑(τ γ)⁻¹ : ZMod (p ^ a)).val • αAut γ v₀
  have hqx₁ : q x₁ = 1 := by
    change q ((↑uΓ⁻¹ : ZMod (p ^ a)).val •
      ∑ γ : Γ, (↑(τ γ)⁻¹ : ZMod (p ^ a)).val • αAut γ v₀) = 1
    rw [hq_smul, map_sum]
    have hterm : ∀ γ : Γ, q ((↑(τ γ)⁻¹ : ZMod (p ^ a)).val • αAut γ v₀) = 1 := fun γ ↦ by
      rw [hq_smul]
      change ZMod.castHom hdvd_pa (ZMod p) (↑(τ γ)⁻¹ : ZMod (p ^ a)) * (χ γ : ZMod p) = 1
      have hinv_τ : ZMod.castHom hdvd_pa (ZMod p) (↑(τ γ)⁻¹ : ZMod (p ^ a)) *
          ZMod.castHom hdvd_pa (ZMod p) (τ γ : ZMod (p ^ a)) = 1 := by
        rw [← map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, map_one]
      rwa [hcast_τ γ] at hinv_τ
    simp_rw [hterm]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, ← Nat.card_eq_fintype_card,
      ← map_natCast (ZMod.castHom hdvd_pa (ZMod p)),
      ← ZMod.coe_unitOfCoprime (Nat.card Γ) (hcop.pow_right a)]
    change ZMod.castHom hdvd_pa (ZMod p) (↑uΓ⁻¹ : ZMod (p ^ a)) *
      ZMod.castHom hdvd_pa (ZMod p) (uΓ : ZMod (p ^ a)) = 1
    rw [← map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, map_one]
  have hα_x₁ : ∀ δ : Γ, αAut δ x₁ = (τ δ : ZMod (p ^ a)).val • x₁ := fun δ ↦ by
    change αAut δ ((↑uΓ⁻¹ : ZMod (p ^ a)).val •
      ∑ γ : Γ, (↑(τ γ)⁻¹ : ZMod (p ^ a)).val • αAut γ v₀) =
      (τ δ : ZMod (p ^ a)).val • ((↑uΓ⁻¹ : ZMod (p ^ a)).val •
        ∑ γ : Γ, (↑(τ γ)⁻¹ : ZMod (p ^ a)).val • αAut γ v₀)
    rw [map_nsmul, map_sum, smul_comm]; congr 1; rw [Finset.smul_sum]
    refine (Fintype.sum_equiv (Equiv.mulLeft δ) _ _ fun γ ↦ ?_).trans rfl
    have hmul : (τ δ : ZMod (p ^ a)) * ↑(τ (δ * γ))⁻¹ = ↑(τ γ)⁻¹ := by
      have hu : τ δ * (τ (δ * γ))⁻¹ = (τ γ)⁻¹ := by
        rw [map_mul, mul_inv_rev, mul_comm (τ δ), mul_assoc, inv_mul_cancel, mul_one]
      exact_mod_cast hu
    change αAut δ ((↑(τ γ)⁻¹ : ZMod (p ^ a)).val • αAut γ v₀) =
      (τ δ : ZMod (p ^ a)).val • ((↑(τ (δ * γ))⁻¹ : ZMod (p ^ a)).val • αAut (δ * γ) v₀)
    rw [map_nsmul, hα_mul, ← mul_nsmul', ← hmod_smul (_ * _), ← ZMod.val_mul, hmul]
  have hex_coord : ∃ coord : M →+ ZMod (p ^ a), coord x₁ = 1 := by
    by_cases hdvd1 : ¬ p ∣ x₁.1.val
    · have hcop1 : Nat.Coprime x₁.1.val (p ^ a) :=
        (hp.coprime_iff_not_dvd.mpr hdvd1).symm.pow_right a
      let ux₁ : (ZMod (p ^ a))ˣ := ZMod.unitOfCoprime x₁.1.val hcop1
      have hux₁ : (ux₁ : ZMod (p ^ a)) = x₁.1 := by
        rw [ZMod.coe_unitOfCoprime, ZMod.natCast_zmod_val]
      refine ⟨{ toFun := fun m ↦ (↑ux₁⁻¹ : ZMod (p ^ a)) * m.1
                map_zero' := mul_zero _
                map_add' := fun m₁ m₂ ↦ mul_add _ m₁.1 m₂.1 }, ?_⟩
      change (↑ux₁⁻¹ : ZMod (p ^ a)) * x₁.1 = 1; rw [← hux₁, Units.inv_mul]
    · push Not at hdvd1
      have hqx1_0 : q (x₁.1, 0) = 0 := by
        obtain ⟨t, ht⟩ := hdvd1
        have h1 : ((x₁.1, (0 : ZMod (p ^ b))) : M) = (p * t) • ((1, 0) : M) := by
          refine Prod.ext ?_ (by simp)
          have hfst : (((p * t) • ((1, 0) : M)).1 : ZMod (p ^ a)) =
              ((p * t : ℕ) : ZMod (p ^ a)) := by simp [nsmul_eq_mul]
          rw [hfst, ← ht, ZMod.natCast_zmod_val]
        rw [h1, map_nsmul, nsmul_eq_mul, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_mul]
      have hqx2_1 : q (0, x₁.2) = 1 := by
        have hsum : x₁ = (x₁.1, 0) + (0, x₁.2) := Prod.ext (add_zero _).symm (zero_add _).symm
        have h := congrArg q hsum
        rw [hqx₁, map_add, hqx1_0, zero_add] at h; exact h.symm
      rcases hba_or_q with rfl | hq01
      · have hdvd2 : ¬ p ∣ x₁.2.val := fun hd2 ↦ by
          obtain ⟨t, ht⟩ := hd2
          have h2 : (((0 : ZMod (p ^ b)), x₁.2) : M) = (p * t) • ((0, 1) : M) := by
            refine Prod.ext (by simp) ?_
            have hsnd : (((p * t) • ((0, 1) : M)).2 : ZMod (p ^ b)) =
                ((p * t : ℕ) : ZMod (p ^ b)) := by simp [nsmul_eq_mul]
            rw [hsnd, ← ht, ZMod.natCast_zmod_val]
          have h0 : q (0, x₁.2) = 0 := by
            rw [h2, map_nsmul, nsmul_eq_mul, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_mul]
          exact one_ne_zero (hqx2_1.symm.trans h0)
        have hcop2 : Nat.Coprime x₁.2.val (p ^ b) :=
          (hp.coprime_iff_not_dvd.mpr hdvd2).symm.pow_right b
        let ux₂ : (ZMod (p ^ b))ˣ := ZMod.unitOfCoprime x₁.2.val hcop2
        have hux₂ : (ux₂ : ZMod (p ^ b)) = x₁.2 := by
          rw [ZMod.coe_unitOfCoprime, ZMod.natCast_zmod_val]
        refine ⟨{ toFun := fun m ↦ (↑ux₂⁻¹ : ZMod (p ^ b)) * m.2
                  map_zero' := mul_zero _
                  map_add' := fun m₁ m₂ ↦ mul_add _ m₁.2 m₂.2 }, ?_⟩
        change (↑ux₂⁻¹ : ZMod (p ^ b)) * x₁.2 = 1; rw [← hux₂, Units.inv_mul]
      · exfalso
        have h2 : (((0 : ZMod (p ^ a)), x₁.2) : M) = x₁.2.val • ((0, 1) : M) := by
          refine Prod.ext (by simp) ?_
          have hsnd : ((x₁.2.val • ((0, 1) : M)).2 : ZMod (p ^ b)) =
              (x₁.2.val : ZMod (p ^ b)) := by simp [nsmul_eq_mul]
          rw [hsnd, ZMod.natCast_zmod_val]
        rw [h2, map_nsmul, hq01, nsmul_zero] at hqx2_1; exact zero_ne_one hqx2_1
  obtain ⟨coord, hcoord_x₁⟩ := hex_coord
  let AM : AddSubgroup M := AddSubgroup.zmultiples x₁
  have hAM_inv : ∀ δ : Γ, AM.map (αAut δ).toAddMonoidHom = AM := by
    have hle : ∀ δ : Γ, AM.map (αAut δ).toAddMonoidHom ≤ AM := fun δ ↦ by
      rw [AddSubgroup.map_le_iff_le_comap, AddSubgroup.zmultiples_le, AddSubgroup.mem_comap]
      change αAut δ x₁ ∈ AddSubgroup.zmultiples x₁
      rw [hα_x₁ δ]; exact nsmul_mem (AddSubgroup.mem_zmultiples x₁) _
    intro δ
    refine le_antisymm (hle δ) fun m hm ↦ ⟨(αAut δ⁻¹) m, hle δ⁻¹ ⟨m, hm, rfl⟩, ?_⟩
    change αAut δ (αAut δ⁻¹ m) = m; rw [← hα_mul, mul_inv_cancel, hα_one]
  let ρ₀ : M →+ M :=
    { toFun := fun m ↦ (coord m).val • x₁
      map_zero' := by simp
      map_add' := fun m₁ m₂ ↦ by rw [map_add, ZMod.val_add, hmod_smul, add_nsmul] }
  have hρ₀_mem : ∀ m : M, ρ₀ m ∈ AM := fun _ ↦ nsmul_mem (AddSubgroup.mem_zmultiples x₁) _
  have hρ₀_id : ∀ m ∈ AM, ρ₀ m = m := by
    intro m hm
    obtain ⟨k, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hm
    have hk : ∃ r : ZMod (p ^ a), k • x₁ = r.val • x₁ := by
      refine ⟨(k : ZMod (p ^ a)), ?_⟩
      have hsub : (k - ((k : ZMod (p ^ a)).val : ℤ)) • x₁ = 0 := by
        have hdvd_k : ((p ^ a : ℕ) : ℤ) ∣ k - ((k : ZMod (p ^ a)).val : ℤ) := by
          rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; simp
        obtain ⟨t, ht⟩ := hdvd_k
        rw [ht, mul_comm, mul_zsmul, natCast_zsmul, hpa_zero, zsmul_zero]
      rw [sub_zsmul, ← sub_eq_add_neg] at hsub
      rw [← (sub_eq_zero.mp hsub).symm, natCast_zsmul]
    obtain ⟨r, hr⟩ := hk; rw [hr]
    change (coord (r.val • x₁)).val • x₁ = r.val • x₁
    have hcr : coord (r.val • x₁) = r := by
      rw [map_nsmul, hcoord_x₁, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
    rw [hcr]
  let ρ : M →+ M :=
    { toFun := fun m ↦ (↑uΓ⁻¹ : ZMod (p ^ a)).val • ∑ γ : Γ, αAut γ (ρ₀ (αAut γ⁻¹ m))
      map_zero' := by simp only [map_zero, Finset.sum_const_zero, smul_zero]
      map_add' := fun m₁ m₂ ↦ by simp only [map_add, Finset.sum_add_distrib, smul_add] }
  have hρ_mem : ∀ m : M, ρ m ∈ AM := fun m ↦
    nsmul_mem (sum_mem fun γ _ ↦ hAM_inv γ ▸ ⟨ρ₀ (αAut γ⁻¹ m), hρ₀_mem _, rfl⟩) _
  have hρ_id : ∀ m ∈ AM, ρ m = m := by
    intro m hm
    have hterm : ∀ γ : Γ, αAut γ (ρ₀ (αAut γ⁻¹ m)) = m := fun γ ↦ by
      have hm' : αAut γ⁻¹ m ∈ AM := hAM_inv γ⁻¹ ▸ ⟨m, hm, rfl⟩
      rw [hρ₀_id _ hm', ← hα_mul, mul_inv_cancel, hα_one]
    change (↑uΓ⁻¹ : ZMod (p ^ a)).val • ∑ γ : Γ, αAut γ (ρ₀ (αAut γ⁻¹ m)) = m
    simp_rw [hterm]
    rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, ← mul_nsmul', ← hmod_smul]
    have huΓ : (↑uΓ⁻¹ * ↑uΓ : ZMod (p ^ a)) = 1 := Units.inv_mul uΓ
    have hpa_gt1 : 1 < p ^ a := one_lt_pow₀ hp.one_lt (by omega)
    have hval_mul : ((↑uΓ⁻¹ : ZMod (p ^ a)).val * Nat.card Γ) % p ^ a = 1 % p ^ a := by
      have hc_val : (uΓ : ZMod (p ^ a)).val = Nat.card Γ % p ^ a := by
        change ((ZMod.unitOfCoprime (Nat.card Γ) (hcop.pow_right a) : ZMod (p ^ a))).val = _
        rw [ZMod.coe_unitOfCoprime, ZMod.val_natCast]
      rw [Nat.mul_mod, ← hc_val, Nat.mod_eq_of_lt (ZMod.val_lt _), ← ZMod.val_mul, huΓ,
        ZMod.val_one'' hpa_gt1.ne', Nat.mod_eq_of_lt hpa_gt1]
    rw [hval_mul, hmod_smul, one_nsmul]
  have hρ_equiv : ∀ (δ : Γ) (m : M), ρ (αAut δ m) = αAut δ (ρ m) := fun δ m ↦ by
    simp only [ρ, AddMonoidHom.coe_mk, ZeroHom.coe_mk, map_nsmul, map_sum]; congr 1
    refine (Fintype.sum_equiv (Equiv.mulLeft δ) _ _ fun γ ↦ ?_).symm
    rw [Equiv.coe_mulLeft, mul_inv_rev]
    have h1 : αAut (γ⁻¹ * δ⁻¹) (αAut δ m) = αAut γ⁻¹ m := by
      rw [← hα_mul, mul_assoc, inv_mul_cancel, mul_one]
    rw [h1, hα_mul δ γ _]
  let BM : AddSubgroup M := ρ.ker
  have hBM_inv : ∀ δ : Γ, BM.map (αAut δ).toAddMonoidHom = BM := by
    have hle : ∀ δ : Γ, BM.map (αAut δ).toAddMonoidHom ≤ BM := by
      rintro δ _ ⟨m, hm, rfl⟩
      change ρ (αAut δ m) = 0; rw [hρ_equiv, AddMonoidHom.mem_ker.mp hm, map_zero]
    intro δ
    refine le_antisymm (hle δ) fun m hm ↦ ⟨αAut δ⁻¹ m, hle δ⁻¹ ⟨m, hm, rfl⟩, ?_⟩
    change αAut δ (αAut δ⁻¹ m) = m; rw [← hα_mul, mul_inv_cancel, hα_one]
  let fPull : Multiplicative M ≃* P := eP.symm
  let a₀ : P := fPull (Multiplicative.ofAdd x₁)
  let A : Subgroup P := (AddSubgroup.toSubgroup AM).map fPull.toMonoidHom
  let B : Subgroup P := (AddSubgroup.toSubgroup BM).map fPull.toMonoidHom
  have hA_eq_zpow : A = Subgroup.zpowers a₀ := by
    ext y; simp only [A, Subgroup.mem_map, MulEquiv.coe_toMonoidHom, Subgroup.mem_zpowers_iff]
    constructor
    · rintro ⟨m, hm, rfl⟩
      obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp (show m.toAdd ∈ AM from hm)
      refine ⟨k, ?_⟩; change (fPull (Multiplicative.ofAdd x₁)) ^ k = fPull m; rw [← map_zpow]
      exact congrArg fPull (Multiplicative.toAdd.injective (by simpa [toAdd_zpow] using hk))
    · rintro ⟨k, rfl⟩
      refine ⟨(Multiplicative.ofAdd x₁) ^ k, ?_, map_zpow fPull _ k⟩
      change ((Multiplicative.ofAdd x₁) ^ k).toAdd ∈ AM; rw [toAdd_zpow]
      exact zsmul_mem (AddSubgroup.mem_zmultiples x₁) k
  have hcardA : Nat.card A = p ^ a := by
    let eAM : ZMod (p ^ a) ≃ AM :=
      { toFun := fun r ↦ ⟨r.val • x₁, nsmul_mem (AddSubgroup.mem_zmultiples x₁) _⟩
        invFun := fun m ↦ coord m.1
        left_inv := fun r ↦ by
          change coord (r.val • x₁) = r; rw [map_nsmul, hcoord_x₁, nsmul_eq_mul, mul_one]
          exact ZMod.natCast_zmod_val r
        right_inv := fun ⟨m, hm⟩ ↦ Subtype.ext (hρ₀_id m hm) }
    have h1 : Nat.card A = Nat.card ↥(AddSubgroup.toSubgroup AM) :=
      Nat.card_congr ((AddSubgroup.toSubgroup AM).equivMapOfInjective
        fPull.toMonoidHom fPull.injective).symm.toEquiv
    have h2 : Nat.card ↥(AddSubgroup.toSubgroup AM) = Nat.card AM :=
      Nat.card_congr
        { toFun := fun x ↦ ⟨x.1.toAdd, x.2⟩
          invFun := fun x ↦ ⟨Multiplicative.ofAdd x.1, x.2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
    rw [h1, h2, ← Nat.card_congr eAM, Nat.card_zmod]
  have hqa₀ : q (eP a₀).toAdd = 1 := by
    change q (eP (eP.symm (Multiplicative.ofAdd x₁))).toAdd = 1; simpa using hqx₁
  have hφ_a₀ : ∀ γ : Γ, φ γ a₀ = a₀ ^ (τ γ : ZMod (p ^ a)).val := fun γ ↦ by
    apply eP.injective; rw [map_pow]; apply Multiplicative.toAdd.injective
    change αAut γ x₁ = ((eP a₀) ^ (τ γ : ZMod (p ^ a)).val).toAdd; rw [hα_x₁ γ, toAdd_pow]
    change (τ γ : ZMod (p ^ a)).val • x₁ =
      (τ γ : ZMod (p ^ a)).val • (eP (eP.symm (Multiplicative.ofAdd x₁))).toAdd; simp
  have hA_cyc : IsCyclic A := hA_eq_zpow ▸ inferInstance
  have hA_inv : ∀ γ : Γ, A.map (φ γ).toMonoidHom = A := fun γ ↦ by
    ext y; simp only [A, Subgroup.mem_map, MulEquiv.coe_toMonoidHom]
    refine ⟨?_, ?_⟩
    · rintro ⟨_, ⟨m, hm, rfl⟩, rfl⟩
      refine ⟨Multiplicative.ofAdd (αAut γ m.toAdd), hAM_inv γ ▸ ⟨m.toAdd, hm, rfl⟩, ?_⟩
      change eP.symm (eP (φ γ (eP.symm m))) = φ γ (eP.symm m); simp
    · rintro ⟨m, hm, rfl⟩
      obtain ⟨m₀, hm₀, hm₀_eq⟩ := (hAM_inv γ).symm ▸ hm
      refine ⟨fPull (Multiplicative.ofAdd m₀), ⟨Multiplicative.ofAdd m₀, hm₀, rfl⟩, ?_⟩
      have hm_eq : (eP.symm.trans ((φ γ).trans eP)) (Multiplicative.ofAdd m₀) = m := hm₀_eq
      simpa using congrArg eP.symm hm_eq
  have hB_inv : ∀ γ : Γ, B.map (φ γ).toMonoidHom = B := fun γ ↦ by
    ext y; simp only [B, Subgroup.mem_map, MulEquiv.coe_toMonoidHom]
    refine ⟨?_, ?_⟩
    · rintro ⟨_, ⟨m, hm, rfl⟩, rfl⟩
      refine ⟨Multiplicative.ofAdd (αAut γ m.toAdd), hBM_inv γ ▸ ⟨m.toAdd, hm, rfl⟩, ?_⟩
      change eP.symm (eP (φ γ (eP.symm m))) = φ γ (eP.symm m); simp
    · rintro ⟨m, hm, rfl⟩
      obtain ⟨m₀, hm₀, hm₀_eq⟩ := (hBM_inv γ).symm ▸ hm
      refine ⟨fPull (Multiplicative.ofAdd m₀), ⟨Multiplicative.ofAdd m₀, hm₀, rfl⟩, ?_⟩
      have hm_eq : (eP.symm.trans ((φ γ).trans eP)) (Multiplicative.ofAdd m₀) = m := hm₀_eq
      simpa using congrArg eP.symm hm_eq
  have hinf : A ⊓ B = ⊥ := by
    rw [eq_bot_iff]
    rintro y ⟨⟨m₁, hm₁, rfl⟩, ⟨m₂, hm₂, heq⟩⟩
    have hm₁₂ : m₁ = m₂ := fPull.injective (by simpa using heq.symm)
    subst hm₁₂
    have h0 : Multiplicative.toAdd m₁ = 0 := (hρ_id _ hm₁).symm.trans hm₂
    change eP.symm (Multiplicative.ofAdd (Multiplicative.toAdd m₁)) = 1; rw [h0]; simp
  have hsup : A ⊔ B = ⊤ := by
    rw [eq_top_iff]; intro y _
    let m : M := (fPull.symm y).toAdd
    have hmA : fPull (Multiplicative.ofAdd (ρ m)) ∈ A := ⟨_, hρ_mem m, rfl⟩
    have hmB : fPull (Multiplicative.ofAdd (m - ρ m)) ∈ B :=
      ⟨_, by change ρ (m - ρ m) = 0; rw [map_sub, hρ_id (ρ m) (hρ_mem m), sub_self], rfl⟩
    have hprod : fPull (Multiplicative.ofAdd (ρ m)) *
        fPull (Multiplicative.ofAdd (m - ρ m)) = y := by
      rw [← map_mul, ← ofAdd_add, add_sub_cancel]; exact fPull.apply_symm_apply y
    exact hprod ▸ Subgroup.mul_mem_sup hmA hmB
  have hB_cyc : IsCyclic B := by
    have hB_p : IsPGroup p B := hP.to_subgroup B
    have hA_p : IsPGroup p A := hP.to_subgroup A
    have _ : Nontrivial A := (Subgroup.nontrivial_iff_ne_bot A).mpr
      (A.one_lt_card_iff_ne_bot.mp (hcardA ▸ one_lt_pow₀ hp.one_lt (by omega)))
    have hrankA : Group.rank A = 1 := Group.isCyclic_iff_rank_eq_one.mp hA_cyc
    let pA : P →* A :=
      { toFun := fun y ↦ ⟨fPull (Multiplicative.ofAdd (ρ (fPull.symm y).toAdd)), ⟨_, hρ_mem _, rfl⟩⟩
        map_one' := Subtype.ext (by simp)
        map_mul' := fun y₁ y₂ ↦ Subtype.ext (by
          change fPull (Multiplicative.ofAdd (ρ (fPull.symm (y₁ * y₂)).toAdd)) =
            fPull (Multiplicative.ofAdd (ρ (fPull.symm y₁).toAdd)) *
              fPull (Multiplicative.ofAdd (ρ (fPull.symm y₂).toAdd))
          rw [← map_mul, ← ofAdd_add, map_mul, toAdd_mul, map_add]) }
    let pB : P →* B :=
      { toFun := fun y ↦
          let m := (fPull.symm y).toAdd
          ⟨fPull (Multiplicative.ofAdd (m - ρ m)), ⟨_, by
            change ρ (m - ρ m) = 0; rw [map_sub, hρ_id (ρ m) (hρ_mem m), sub_self], rfl⟩⟩
        map_one' := Subtype.ext (by simp)
        map_mul' := fun y₁ y₂ ↦ Subtype.ext (by
          change fPull (Multiplicative.ofAdd
              ((fPull.symm (y₁ * y₂)).toAdd - ρ (fPull.symm (y₁ * y₂)).toAdd)) =
            fPull (Multiplicative.ofAdd ((fPull.symm y₁).toAdd - ρ (fPull.symm y₁).toAdd)) *
              fPull (Multiplicative.ofAdd ((fPull.symm y₂).toAdd - ρ (fPull.symm y₂).toAdd))
          rw [← map_mul, ← ofAdd_add, map_mul, toAdd_mul, map_add, sub_add_sub_comm]) }
    let πAB : P →* (A ⧸ frattini A) × (B ⧸ frattini B) :=
      ((QuotientGroup.mk' (frattini A)).comp pA).prod ((QuotientGroup.mk' (frattini B)).comp pB)
    have hπ_surj : Function.Surjective πAB := by
      rintro ⟨qa, qb⟩
      obtain ⟨⟨_, ⟨mA, hmA, rfl⟩⟩, rfl⟩ := QuotientGroup.mk'_surjective (frattini A) qa
      obtain ⟨⟨_, ⟨mB, hmB, rfl⟩⟩, rfl⟩ := QuotientGroup.mk'_surjective (frattini B) qb
      refine ⟨fPull (mA * mB), ?_⟩
      have hρA : ρ mA.toAdd = mA.toAdd := hρ_id _ hmA
      have hρB : ρ mB.toAdd = 0 := hmB
      have hpA_eq : pA (fPull (mA * mB)) = ⟨fPull mA, ⟨mA, hmA, rfl⟩⟩ := Subtype.ext (by
        change fPull (Multiplicative.ofAdd (ρ (fPull.symm (fPull (mA * mB))).toAdd)) = fPull mA
        rw [fPull.symm_apply_apply, toAdd_mul, map_add, hρA, hρB, add_zero, ofAdd_toAdd])
      have hpB_eq : pB (fPull (mA * mB)) = ⟨fPull mB, ⟨mB, hmB, rfl⟩⟩ := Subtype.ext (by
        change fPull (Multiplicative.ofAdd ((fPull.symm (fPull (mA * mB))).toAdd -
          ρ (fPull.symm (fPull (mA * mB))).toAdd)) = fPull mB
        rw [fPull.symm_apply_apply, toAdd_mul, map_add, hρA, hρB, add_zero,
          add_sub_cancel_left, ofAdd_toAdd])
      exact Prod.ext (congrArg (QuotientGroup.mk' (frattini A)) hpA_eq)
        (congrArg (QuotientGroup.mk' (frattini B)) hpB_eq)
    have _ : Group.IsMetacyclic ((A ⧸ frattini A) × (B ⧸ frattini B)) :=
      Group.IsMetacyclic.of_surjective πAB hπ_surj
    have hdvd_sq : Nat.card ((A ⧸ frattini A) × (B ⧸ frattini B)) ∣ p ^ 2 :=
      Group.IsMetacyclic.natCard_dvd_sq_of_pow_prime_eq_one hp fun ⟨qa, qb⟩ ↦
        Prod.ext (hA_p.quotient_frattini_pow_eq_one qa) (hB_p.quotient_frattini_pow_eq_one qb)
    rw [Nat.card_prod, hA_p.natCard_quotient_frattini_eq_pow_rank,
      hB_p.natCard_quotient_frattini_eq_pow_rank, hrankA, ← pow_add] at hdvd_sq
    have hle2 : 1 + Group.rank B ≤ 2 := (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp hdvd_sq
    exact Group.isCyclic_iff_rank_le_one.mpr (by omega)
  exact ⟨a₀, A, B, χ, hA_eq_zpow, hcardA, hqa₀, hφ_a₀, hA_cyc, hB_cyc, hA_inv, hB_inv, hinf, hsup⟩

/-- **Coprime automorphism trichotomy for commutative metacyclic $p$-groups**: under a coprime
action $\varphi : \Gamma \to \mathrm{Aut}(P)$, a finite commutative metacyclic $p$-group $P$ is
either cyclic, homocyclic `Multiplicative (ZMod (p ^ k) × ZMod (p ^ k))` ($k \ge 1$), or an
internal direct product of two $\Gamma$-invariant cyclic subgroups $A$ and $B$ with $|A| > |B|$. -/
theorem coprime_abelian_metacyclic_cases {P Γ : Type*} [Group P] [Group Γ] [Finite P]
    [Finite Γ] {p : ℕ} (hp : p.Prime) (hP : IsPGroup p P) [Group.IsMetacyclic P]
    [IsMulCommutative P] (φ : Γ →* MulAut P) (hcop : Nat.Coprime (Nat.card Γ) p) :
    IsCyclic P ∨
      (∃ k ≥ 1, Nonempty (P ≃* Multiplicative (ZMod (p ^ k) × ZMod (p ^ k)))) ∨
      (∃ (a b : ℕ) (hb1 : 1 ≤ b) (hlt : b < a) (a₀ : P) (A B : Subgroup P) (χ : Γ →* (ZMod p)ˣ),
        A = Subgroup.zpowers a₀ ∧ Nat.card A = p ^ a ∧ Nat.card B = p ^ b ∧
        (∀ γ : Γ,
          φ γ a₀ =
            a₀ ^ (teichmullerUnitHom hp (le_trans hb1 hlt.le) (χ γ) : ZMod (p ^ a)).val) ∧
        IsCyclic A ∧ IsCyclic B ∧
        (∀ γ : Γ, A.map (φ γ).toMonoidHom = A) ∧
        (∀ γ : Γ, B.map (φ γ).toMonoidHom = B) ∧ A ⊓ B = ⊥ ∧ A ⊔ B = ⊤) := by
  have _ : Fact p.Prime := ⟨hp⟩
  let _ : CommGroup P := { ‹Group P› with mul_comm := IsMulCommutative.is_comm.comm }
  have hrank : Group.rank P ≤ 2 := rank_le_two_of_metacyclic_pGroup hp hP
  rw [CommGroup.rank_eq_length_invariantFactors P] at hrank
  by_cases hle1 : (CommGroup.invariantFactors P).length ≤ 1
  · exact Or.inl (CommGroup.isCyclic_iff_length_invariantFactors_le_one.mpr hle1)
  · have hlen2 : (CommGroup.invariantFactors P).length = 2 := by omega
    have hchain := CommGroup.isInvariantFactorChain_invariantFactors P
    have hprod := CommGroup.prod_invariantFactors P
    rcases hd : CommGroup.invariantFactors P with _ | ⟨d₀, _ | ⟨d₁, _ | _⟩⟩
    · simp [hd] at hlen2
    · simp [hd] at hlen2
    swap
    · simp [hd] at hlen2
    rw [hd, AddCommGroup.isInvariantFactorChain_cons_cons_iff,
      AddCommGroup.isInvariantFactorChain_singleton_iff] at hchain
    rcases hchain with ⟨hd₀_gt, hdvd₀₁, _⟩
    rw [hd, List.prod_cons, List.prod_cons, List.prod_nil, mul_one] at hprod
    obtain ⟨N, hcardP⟩ := IsPGroup.iff_card.mp hP
    have hd₀_dvd : d₀ ∣ p ^ N := ⟨d₁, hcardP.symm.trans hprod.symm⟩
    have hd₁_dvd : d₁ ∣ p ^ N := ⟨d₀, hcardP.symm.trans (mul_comm d₀ d₁ ▸ hprod.symm)⟩
    obtain ⟨b, -, rfl⟩ := (Nat.dvd_prime_pow hp).mp hd₀_dvd
    obtain ⟨a, -, rfl⟩ := (Nat.dvd_prime_pow hp).mp hd₁_dvd
    have hb1 : 1 ≤ b := by
      rcases eq_or_ne b 0 with rfl | hb0
      · simp at hd₀_gt
      · omega
    have hba : b ≤ a := (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp hdvd₀₁
    obtain ⟨ePi2⟩ := (CommGroup.invariantFactors_eq_iff.mp hd).2
    let eSwap : (∀ i : Fin [p ^ b, p ^ a].length, Multiplicative (ZMod [p ^ b, p ^ a][i])) ≃*
        Multiplicative (ZMod (p ^ a) × ZMod (p ^ b)) :=
      { toFun := fun f ↦ Multiplicative.ofAdd ((f ⟨1, by simp⟩).toAdd, (f ⟨0, by simp⟩).toAdd)
        invFun := fun x i ↦ Fin.cases (Multiplicative.ofAdd x.toAdd.2)
          (fun j ↦ Fin.cases (Multiplicative.ofAdd x.toAdd.1) (fun k ↦ Fin.elim0 k) j) i
        left_inv := fun f ↦ by
          ext ⟨i, hi⟩; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> rfl
        right_inv := fun _ ↦ rfl
        map_mul' := fun _ _ ↦ rfl }
    let eP : P ≃* Multiplicative (ZMod (p ^ a) × ZMod (p ^ b)) := ePi2.trans eSwap
    rcases eq_or_lt_of_le hba with rfl | hlt
    · exact Or.inr (Or.inl ⟨b, hb1, ⟨eP⟩⟩)
    · right; right
      have hdvd_pa : p ∣ p ^ a := dvd_pow_self p (by omega)
      let q : (ZMod (p ^ a) × ZMod (p ^ b)) →+ ZMod p :=
        (ZMod.castHom hdvd_pa (ZMod p)).toAddMonoidHom.comp (AddMonoidHom.fst _ _)
      have hker_q : ∀ m : ZMod (p ^ a) × ZMod (p ^ b), q m = 0 ↔ (p ^ (a - 1)) • m = 0 := by
        rintro ⟨z₁, z₂⟩
        have hz₂ : (p ^ (a - 1)) • z₂ = 0 := by
          obtain ⟨c, hc⟩ := Nat.pow_dvd_pow p (show b ≤ a - 1 by omega); rw [nsmul_eq_mul, hc]; simp
        have hrhs : (p ^ (a - 1)) • (z₁, z₂) = 0 ↔ (p ^ (a - 1)) • z₁ = 0 := by
          rw [Prod.ext_iff, Prod.smul_fst, Prod.smul_snd, hz₂, Prod.fst_zero, Prod.snd_zero,
            and_iff_left rfl]
        rw [hrhs]
        change ZMod.castHom hdvd_pa (ZMod p) z₁ = 0 ↔ (p ^ (a - 1)) • z₁ = 0
        rw [← ZMod.natCast_zmod_val z₁, map_natCast, ZMod.natCast_eq_zero_iff,
          nsmul_eq_mul, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff]
        have hdvd_iff : ∀ k : ℕ, p ∣ k ↔ p ^ a ∣ p ^ (a - 1) * k := fun k ↦ by
          have hpa_eq : p ^ a = p ^ (a - 1) * p := by rw [← pow_succ]; congr 1; omega
          rw [hpa_eq]; exact (Nat.mul_dvd_mul_iff_left (pow_pos hp.pos (a - 1))).symm
        exact hdvd_iff z₁.val
      have hker_inv : ∀ (γ : Γ) (m : ZMod (p ^ a) × ZMod (p ^ b)),
          q m = 0 → q ((eP (φ γ (eP.symm (Multiplicative.ofAdd m)))).toAdd) = 0 := fun γ m hm0 ↦ by
        let αAut : AddAut (ZMod (p ^ a) × ZMod (p ^ b)) :=
          MulEquiv.toAdditive (eP.symm.trans ((φ γ).trans eP))
        exact (hker_q (αAut m)).mpr (by rw [← map_nsmul, (hker_q m).mp hm0, map_zero])
      obtain ⟨a₀, A, B, χ, hA_eq, hcardA, _, hφ_a₀, hA_cyc, hB_cyc, hA_inv, hB_inv, hinf, hsup⟩ :=
        split_by_invariant_hyperplane hp hP hb1 hba eP φ hcop q (1, 0)
          (map_one (ZMod.castHom hdvd_pa (ZMod p)))
          (Or.inr (map_zero (ZMod.castHom hdvd_pa (ZMod p)))) hker_inv
      have hcardB : Nat.card B = p ^ b := by
        have hcomp : A.IsComplement' B := Subgroup.isComplement'_of_disjoint_and_mul_eq_univ
          (disjoint_iff.mpr hinf) (by
            have hmul : (A : Set P) * (B : Set P) = ↑(A ⊔ B) := (Subgroup.normal_mul A B).symm
            rw [hmul, hsup, Subgroup.coe_top])
        have hmul_card := hcomp.card_mul_card
        rw [hcardA, ← hprod] at hmul_card
        exact Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos a) (by linarith)
      exact ⟨a, b, hb1, hlt, a₀, A, B, χ, hA_eq, hcardA, hcardB, hφ_a₀,
        hA_cyc, hB_cyc, hA_inv, hB_inv, hinf, hsup⟩

/-! ### 3. Commutator-central power calculus and metacyclic $2$-groups -/

/-- Power of a product in a group of nilpotency class at most $2$ (`commutator G ≤ center G`). -/
lemma mul_pow_eq_of_commutator_le_center {G : Type*} [Group G]
    (hc : commutator G ≤ Subgroup.center G) (a b : G) (n : ℕ) :
    (a * b) ^ n = a ^ n * b ^ n * ⁅b, a⁆ ^ n.choose 2 := by
  have hba_center : ⁅b, a⁆ ∈ Subgroup.center G :=
    hc (_root_.commutator_def G ▸
      Subgroup.commutator_mem_commutator (Subgroup.mem_top b) (Subgroup.mem_top a))
  have hcomm : ∀ k : ℕ, ∀ g : G, Commute (⁅b, a⁆ ^ k) g := fun k g ↦
    Commute.pow_left (show Commute ⁅b, a⁆ g from (Subgroup.mem_center_iff.mp hba_center g).symm) k
  have hba_pow : ∀ k : ℕ, b ^ k * a = a * b ^ k * ⁅b, a⁆ ^ k := fun k ↦ by
    have h1 := commutatorElement_pow_left_of_commutator_le_center hc b a k
    calc b ^ k * a = (b ^ k * a * (b ^ k)⁻¹ * a⁻¹) * (a * b ^ k) := by group
      _ = ⁅b, a⁆ ^ k * (a * b ^ k) := by rw [← commutatorElement_def, h1]
      _ = a * b ^ k * ⁅b, a⁆ ^ k := (hcomm k (a * b ^ k)).eq
  induction n with
  | zero => simp
  | succ n ih =>
    calc (a * b) ^ (n + 1)
        = a ^ n * b ^ n * ⁅b, a⁆ ^ n.choose 2 * (a * b) := by rw [pow_succ, ih]
      _ = a ^ n * b ^ n * (a * b) * ⁅b, a⁆ ^ n.choose 2 := by
            rw [mul_assoc (a ^ n * b ^ n), (hcomm _ (a * b)).eq, ← mul_assoc]
      _ = a ^ n * (a * b ^ n * ⁅b, a⁆ ^ n) * b * ⁅b, a⁆ ^ n.choose 2 := by
            simp only [mul_assoc]; rw [← mul_assoc (b ^ n), hba_pow n]; simp only [mul_assoc]
      _ = (a ^ n * a) * (b ^ n * b) * (⁅b, a⁆ ^ n * ⁅b, a⁆ ^ n.choose 2) := by
            simp only [mul_assoc, (hcomm n b).eq]
      _ = a ^ (n + 1) * b ^ (n + 1) * ⁅b, a⁆ ^ (n + 1).choose 2 := by
            rw [← pow_succ a n, ← pow_succ b n, ← pow_add,
              Nat.choose_succ_succ' n 1, Nat.choose_one_right]

/-- Every normal subgroup of prime order `p` in a finite $p$-group lies in the center. -/
lemma normal_le_center_of_card_eq_prime {p : ℕ} [Fact p.Prime] {G : Type*} [Group G]
    [Finite G] (hG : IsPGroup p G) (N : Subgroup G) [N.Normal] (hcard : Nat.card N = p) :
    N ≤ Subgroup.center G := by
  have hp : p.Prime := Fact.out
  have _ : Group.IsNilpotent G := hG.isNilpotent
  have hne : N ≠ ⊥ := N.one_lt_card_iff_ne_bot.mp (hcard ▸ hp.one_lt)
  have hinf_ne : N ⊓ Subgroup.center G ≠ ⊥ := Group.IsNilpotent.inf_center_ne_bot_of_normal hne
  have hgt : 1 < Nat.card ↥(N ⊓ Subgroup.center G) :=
    (N ⊓ Subgroup.center G).one_lt_card_iff_ne_bot.mpr hinf_ne
  have hdvd : Nat.card ↥(N ⊓ Subgroup.center G) ∣ p :=
    hcard ▸ Subgroup.card_dvd_of_le inf_le_left
  have heq : Nat.card ↥(N ⊓ Subgroup.center G) = Nat.card N :=
    ((hp.eq_one_or_self_of_dvd _ hdvd).resolve_left hgt.ne').trans hcard.symm
  have hsub := Subgroup.eq_of_le_of_card_ge (inf_le_left : N ⊓ Subgroup.center G ≤ N) heq.ge
  exact hsub ▸ inf_le_right

/-- Any finite metacyclic group in which every element has `m`-th power `1` (`1 ≤ m`) has
cardinality at most `m * m`. -/
lemma natCard_le_sq_of_isMetacyclic_forall_pow_eq_one {G : Type*} [Group G]
    [Group.IsMetacyclic G] {m : ℕ} (hm : 1 ≤ m) (hpow : ∀ g : G, g ^ m = 1) :
    Nat.card G ≤ m * m := by
  obtain ⟨N, hN_norm, hN_cyc, hQN_cyc⟩ :=
    Group.IsMetacyclic.exists_normal_isCyclic_quotient (G := G)
  have _ := hN_norm; have _ := hN_cyc; have _ := hQN_cyc
  obtain ⟨a, ha⟩ := isCyclic_iff_exists_zpowers_eq_top.mp hN_cyc
  obtain ⟨b, hb⟩ := isCyclic_iff_exists_zpowers_eq_top.mp hQN_cyc
  have ha_le : Nat.card N ≤ m := by
    have hcardN : Nat.card N = orderOf a := by
      rw [← Subgroup.card_top (G := N), ← ha, Nat.card_zpowers]
    exact hcardN ▸ Nat.le_of_dvd hm (orderOf_dvd_iff_pow_eq_one.mpr (Subtype.ext (hpow a.1)))
  have hb_le : Nat.card (G ⧸ N) ≤ m := by
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective N b
    have h1 : (QuotientGroup.mk' N x) ^ m = 1 := by rw [← map_pow, hpow x, map_one]
    have hcardQ : Nat.card (G ⧸ N) = orderOf (QuotientGroup.mk' N x) := by
      rw [← Subgroup.card_top (G := G ⧸ N), ← hb, Nat.card_zpowers]
    exact hcardQ ▸ Nat.le_of_dvd hm (orderOf_dvd_iff_pow_eq_one.mpr h1)
  rw [Subgroup.card_eq_card_quotient_mul_card_subgroup N]
  exact Nat.mul_le_mul hb_le ha_le

/-- Every finite non-abelian metacyclic $p$-group `P` admits a characteristic normal subgroup
`K ≤ commutator P` (namely `frattini (commutator P)`) of index `p` inside `commutator P`. -/
lemma exists_characteristic_le_commutator_card_quotient_prime {p : ℕ} [Fact p.Prime]
    {P : Type*} [Group P] [Finite P] (hP : IsPGroup p P) [Group.IsMetacyclic P]
    (hnc : ¬ IsMulCommutative P) :
    ∃ K : Subgroup P, K.Normal ∧ (∀ α : MulAut P, K.map α.toMonoidHom = K) ∧
      K ≤ commutator P ∧ Nat.card (commutator P ⧸ K.subgroupOf (commutator P)) = p := by
  let D : Subgroup P := commutator P
  have hD_ne : D ≠ ⊥ := mt Subgroup.commutator_eq_bot_iff_le_centralizer.mp fun hle ↦
    hnc ⟨⟨fun a b ↦ Subgroup.mem_centralizer_iff.mp (hle (Subgroup.mem_top b)) a
      (Subgroup.mem_top a)⟩⟩
  have _ : IsCyclic D := Group.IsMetacyclic.isCyclic_commutator P
  have _ : Nontrivial D := (Subgroup.nontrivial_iff_ne_bot D).mpr hD_ne
  have hD_p : IsPGroup p D := hP.to_subgroup D
  let ΦD : Subgroup D := frattini D
  let K : Subgroup P := ΦD.map D.subtype
  have _ : K.Normal := ConjAct.normal_of_characteristic_of_normal
  have hK_le : K ≤ D := Subgroup.map_subtype_le ΦD
  have hK_inv : ∀ α : MulAut P, K.map α.toMonoidHom = K := fun α ↦ by
    have hD_inv : D.map α.toMonoidHom = D := characteristic_map_eq D α
    let αD : MulAut D := (α.subgroupMap D).trans (MulEquiv.subgroupCongr hD_inv)
    have hΦ_inv : ΦD.map αD.toMonoidHom = ΦD := characteristic_map_eq ΦD αD
    ext y; rw [Subgroup.mem_map]; constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨u, hu, rfl⟩ := (show x ∈ ΦD.map D.subtype from hx)
      exact ⟨αD u, hΦ_inv ▸ ⟨u, hu, rfl⟩, rfl⟩
    · intro hy
      obtain ⟨v, hv, rfl⟩ := (show y ∈ ΦD.map D.subtype from hy)
      obtain ⟨u, hu, huv⟩ := hΦ_inv.symm ▸ hv
      exact ⟨u.1, ⟨u, hu, rfl⟩, congrArg Subtype.val huv⟩
  have hsub_eq : K.subgroupOf D = ΦD := by ext x; simp [K, Subgroup.mem_subgroupOf]
  have hrankD : Group.rank D = 1 := Group.isCyclic_iff_rank_eq_one.mp inferInstance
  have hcard_quot : Nat.card (D ⧸ K.subgroupOf D) = p := by
    rw [hsub_eq, hD_p.natCard_quotient_frattini_eq_pow_rank, hrankD, pow_one]
  exact ⟨K, inferInstance, hK_inv, hK_le, hcard_quot⟩

private lemma index_two_invariant_line_blocks_coprime_action {Q Γ : Type*} [Group Q] [Group Γ]
    [Finite Q] (hQ : IsPGroup 2 Q) [Group.IsMetacyclic Q]
    (φ : Γ →* MulAut Q) (hcop : Nat.Coprime (Nat.card Γ) 2)
    (M : Subgroup Q) (hM_idx : M.index = 2)
    (hM_inv : ∀ γ : Γ, M.map (φ γ).toMonoidHom = M) :
    ∀ γ : Γ, φ γ = 1 := by
  have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have _ : M.Normal := Subgroup.normal_of_index_eq_two hM_idx
  have hcoatom : IsCoatom M := by
    refine ⟨fun htop ↦ ?_, fun L hML ↦ ?_⟩
    · rw [htop, Subgroup.index_top] at hM_idx; omega
    · have hdvd := Subgroup.relIndex_mul_index hML.le; rw [hM_idx] at hdvd
      rcases (Nat.dvd_prime Nat.prime_two).mp ⟨L.index, hdvd.symm⟩ with h1 | h2
      · exact absurd (Subgroup.relIndex_eq_one.mp h1) hML.not_ge
      · rw [h2] at hdvd; exact Subgroup.index_eq_one.mp (by omega : L.index = 1)
  have hΦ_le_M : frattini Q ≤ M := frattini_le_coatom hcoatom
  let ΦQ : Subgroup Q := frattini Q
  let V := Q ⧸ ΦQ
  let φV : Γ →* MulAut V := invariantQuotientAut φ ΦQ (fun γ ↦ characteristic_map_eq ΦQ (φ γ))
  let MV : Subgroup V := M.map (QuotientGroup.mk' ΦQ)
  have hMV_idx : MV.index = 2 := by
    have hcomap : MV.comap (QuotientGroup.mk' ΦQ) = M := by
      rw [Subgroup.comap_map_eq, QuotientGroup.ker_mk', sup_of_le_left hΦ_le_M]
    rw [← Subgroup.index_comap_of_surjective MV (QuotientGroup.mk'_surjective ΦQ), hcomap, hM_idx]
  have hV_p : IsPGroup 2 V := hQ.to_quotient ΦQ
  have hcardV_dvd : Nat.card V ∣ 4 := by
    rw [hQ.natCard_quotient_frattini_eq_pow_rank]
    exact Nat.pow_dvd_pow 2 (rank_le_two_of_metacyclic_pGroup Nat.prime_two hQ)
  have hcardMV_dvd : Nat.card MV ∣ 2 := by
    have hmul := MV.card_mul_index; rw [hMV_idx] at hmul
    exact (Nat.mul_dvd_mul_iff_right (by decide : 0 < 2)).mp (hmul ▸ hcardV_dvd)
  have _ : MV.Normal := Subgroup.normal_of_index_eq_two hMV_idx
  have _ : IsCyclic MV := by
    rcases (Nat.dvd_prime Nat.prime_two).mp hcardMV_dvd with h1 | h2
    · have _ : Subsingleton MV := (Nat.card_eq_one_iff_unique.mp h1).1; infer_instance
    · exact isCyclic_of_prime_card h2
  have _ : IsCyclic (V ⧸ MV) := isCyclic_of_prime_card (Subgroup.index_eq_card MV ▸ hMV_idx)
  have hMV_inv : ∀ γ : Γ, MV.map (φV γ).toMonoidHom = MV := fun γ ↦ by
    ext q; obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective ΦQ q; simp only [MV, Subgroup.mem_map]
    refine ⟨?_, ?_⟩
    · rintro ⟨_, ⟨m, hm, rfl⟩, hq⟩; exact ⟨φ γ m, hM_inv γ ▸ ⟨m, hm, rfl⟩, hq⟩
    · rintro ⟨m, hm, hq⟩
      obtain ⟨m₀, hm₀, hm₀_eq⟩ := (hM_inv γ).symm ▸ hm
      refine ⟨QuotientGroup.mk' ΦQ m₀, ⟨m₀, hm₀, rfl⟩, ?_⟩
      change φV γ (QuotientGroup.mk m₀) = QuotientGroup.mk x
      rw [invariantQuotientAut_mk φ ΦQ _ γ m₀, show φ γ m₀ = m from hm₀_eq]; exact hq
  have hMV_triv := trivial_action_on_cyclic_two_group (hV_p.to_subgroup MV)
    (invariantSubgroupAut φV MV hMV_inv) hcop
  have hQMV_triv := trivial_action_on_cyclic_two_group (hV_p.to_quotient MV)
    (invariantQuotientAut φV MV hMV_inv) hcop
  intro γ
  have hcop_γ : (orderOf (φ γ)).Coprime 2 :=
    hcop.coprime_dvd_left ((orderOf_map_dvd φ γ).trans (orderOf_dvd_natCard γ))
  have hcop_γV : (orderOf (φV γ)).Coprime 2 :=
    hcop.coprime_dvd_left ((orderOf_map_dvd φV γ).trans (orderOf_dvd_natCard γ))
  have hφV_one : φV γ = 1 :=
    eq_one_of_coprime_trivial_on_normal_and_quotient Nat.prime_two hV_p φV MV hMV_inv
      hcop_γV (hMV_triv γ) (hQMV_triv γ)
  have hker_frat : φ γ ∈ (MulAut.mapQuotient (frattini Q)).ker := by
    rw [MulAut.mem_ker_mapQuotient_iff]; intro x
    exact (invariantQuotientAut_mk φ ΦQ _ γ x).symm.trans
      (DFunLike.congr_fun hφV_one (QuotientGroup.mk x))
  exact hQ.eq_one_of_mem_ker_mapQuotient_frattini_of_coprime hker_frat hcop_γ

/-- Any surjective homomorphism maps `commutator G` onto `commutator H`. -/
lemma map_commutator_surjective {G H : Type*} [Group G] [Group H]
    {f : G →* H} (hf : Function.Surjective f) :
    (commutator G).map f = commutator H := by
  rw [_root_.commutator_def, _root_.commutator_def, Subgroup.map_commutator, Subgroup.map_top,
    f.range_eq_top_of_surjective hf]

/-- Every commutative group has trivial commutator subgroup (`commutator G = ⊥`). -/
lemma commutator_eq_bot_of_comm {G : Type*} [Group G] [IsMulCommutative G] :
    commutator G = ⊥ := by
  rw [_root_.commutator_def, Subgroup.commutator_eq_bot_iff_le_centralizer]
  exact fun x _ y _ ↦ IsMulCommutative.is_comm.comm y x

/-- **Classification of metacyclic $2$-groups admitting a nontrivial coprime operator action**:
any finite metacyclic $2$-group $P$ admitting a coprime action
$\varphi : \Gamma \to \mathrm{Aut}(P)$ with $\exists \gamma,\; \varphi(\gamma) \neq 1$ is either
homocyclic `Multiplicative (ZMod (2 ^ k) × ZMod (2 ^ k))` ($k \ge 1$) or isomorphic to
`QuaternionGroup 2`. -/
theorem two_metacyclic_nontrivial_coprime_cases {P Γ : Type*} [Group P] [Group Γ]
    [Finite P] [Finite Γ] (hP : IsPGroup 2 P) [Group.IsMetacyclic P]
    (φ : Γ →* MulAut P) (hcop : Nat.Coprime (Nat.card Γ) 2)
    (hnt : ∃ γ : Γ, φ γ ≠ 1) :
    (∃ k ≥ 1, Nonempty (P ≃* Multiplicative (ZMod (2 ^ k) × ZMod (2 ^ k)))) ∨
      Nonempty (P ≃* QuaternionGroup 2) := by
  have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨γ₀, hγ₀_ne⟩ := hnt
  have hnot_cyc : ¬ IsCyclic P := fun _ ↦
    hγ₀_ne (trivial_action_on_cyclic_two_group hP φ hcop γ₀)
  by_cases hcomm : IsMulCommutative P
  · rcases coprime_abelian_metacyclic_cases Nat.prime_two hP φ hcop with
      hcyc | ⟨k, hk, he⟩ | ⟨_, _, _, _, _, A, B, _, _, _, _, _, hA_cyc, hB_cyc, hA_inv, hB_inv,
        _, hsup⟩
    · exact (hnot_cyc hcyc).elim
    · exact Or.inl ⟨k, hk, he⟩
    · exfalso
      have hA_triv := trivial_action_on_cyclic_two_group (hP.to_subgroup A)
        (invariantSubgroupAut φ A hA_inv) hcop γ₀
      have hB_triv := trivial_action_on_cyclic_two_group (hP.to_subgroup B)
        (invariantSubgroupAut φ B hB_inv) hcop γ₀
      apply hγ₀_ne; ext x
      have hx_mul : x ∈ (A : Set P) * (B : Set P) := by
        rw [(Subgroup.normal_mul A B).symm, hsup]; trivial
      obtain ⟨a, ha, b, hb, rfl⟩ := Set.mem_mul.mp hx_mul
      have ha' : φ γ₀ a = a := by
        simpa only [coe_invariantSubgroupAut_apply, MulAut.one_apply] using
          congrArg Subtype.val (DFunLike.congr_fun hA_triv ⟨a, ha⟩)
      have hb' : φ γ₀ b = b := by
        simpa only [coe_invariantSubgroupAut_apply, MulAut.one_apply] using
          congrArg Subtype.val (DFunLike.congr_fun hB_triv ⟨b, hb⟩)
      rw [map_mul, ha', hb', MulAut.one_apply]
  · right
    let D : Subgroup P := commutator P
    have _ : IsCyclic D := Group.IsMetacyclic.isCyclic_commutator P
    have hD_inv : ∀ γ : Γ, D.map (φ γ).toMonoidHom = D := fun γ ↦ characteristic_map_eq D (φ γ)
    have hD_triv := trivial_action_on_cyclic_two_group (hP.to_subgroup D)
      (invariantSubgroupAut φ D hD_inv) hcop
    let φAb : Γ →* MulAut (P ⧸ D) := invariantQuotientAut φ D hD_inv
    have hAb_nt : ∃ γ : Γ, φAb γ ≠ 1 := by
      refine ⟨γ₀, fun hAb1 ↦ hγ₀_ne ?_⟩
      have hcop_γ₀ : (orderOf (φ γ₀)).Coprime 2 :=
        hcop.coprime_dvd_left ((orderOf_map_dvd φ γ₀).trans (orderOf_dvd_natCard γ₀))
      exact eq_one_of_coprime_trivial_on_normal_and_quotient Nat.prime_two hP φ D hD_inv
        hcop_γ₀ (hD_triv γ₀) hAb1
    have _ : IsMulCommutative (P ⧸ D) :=
      Subgroup.Normal.quotient_commutative_iff_commutator_le.mpr le_rfl
    have _ : Group.IsMetacyclic (P ⧸ D) :=
      Group.IsMetacyclic.of_surjective (QuotientGroup.mk' D) (QuotientGroup.mk'_surjective D)
    obtain ⟨k, hk1, ⟨eAb⟩⟩ : ∃ k ≥ 1,
        Nonempty ((P ⧸ D) ≃* Multiplicative (ZMod (2 ^ k) × ZMod (2 ^ k))) := by
      rcases coprime_abelian_metacyclic_cases Nat.prime_two (hP.to_quotient D) φAb hcop with
        hcyc | hk_homo | ⟨_, _, _, _, _, QA, QB, _, _, _, _, _, hQA_cyc, hQB_cyc, hQA_inv, hQB_inv,
          _, hQ_sup⟩
      · obtain ⟨γ₁, hγ₁⟩ := hAb_nt
        exact (hγ₁ (trivial_action_on_cyclic_two_group (hP.to_quotient D) φAb hcop γ₁)).elim
      · exact hk_homo
      · exfalso
        obtain ⟨γ₁, hγ₁⟩ := hAb_nt
        have hQA_triv := trivial_action_on_cyclic_two_group ((hP.to_quotient D).to_subgroup QA)
          (invariantSubgroupAut φAb QA hQA_inv) hcop γ₁
        have hQB_triv := trivial_action_on_cyclic_two_group ((hP.to_quotient D).to_subgroup QB)
          (invariantSubgroupAut φAb QB hQB_inv) hcop γ₁
        apply hγ₁; ext q
        have hq_mul : q ∈ (QA : Set (P ⧸ D)) * (QB : Set (P ⧸ D)) := by
          rw [(Subgroup.normal_mul QA QB).symm, hQ_sup]; trivial
        obtain ⟨a, ha, b, hb, rfl⟩ := Set.mem_mul.mp hq_mul
        have ha' : φAb γ₁ a = a := by
          simpa only [coe_invariantSubgroupAut_apply, MulAut.one_apply] using
            congrArg Subtype.val (DFunLike.congr_fun hQA_triv ⟨a, ha⟩)
        have hb' : φAb γ₁ b = b := by
          simpa only [coe_invariantSubgroupAut_apply, MulAut.one_apply] using
            congrArg Subtype.val (DFunLike.congr_fun hQB_triv ⟨b, hb⟩)
        rw [map_mul, ha', hb', MulAut.one_apply]
    obtain ⟨K, hK_norm, hK_inv, hKD, hDK_card⟩ :=
      exists_characteristic_le_commutator_card_quotient_prime hP hcomm
    have _ := hK_norm
    let Q := P ⧸ K
    have hQ_p : IsPGroup 2 Q := hP.to_quotient K
    have _ : Group.IsMetacyclic Q :=
      Group.IsMetacyclic.of_surjective (QuotientGroup.mk' K) (QuotientGroup.mk'_surjective K)
    let φQ : Γ →* MulAut Q := invariantQuotientAut φ K (fun γ ↦ hK_inv (φ γ))
    have hDQ_eq : commutator Q = D.map (QuotientGroup.mk' K) :=
      (map_commutator_surjective (QuotientGroup.mk'_surjective K)).symm
    have hcard_DQ : Nat.card (commutator Q) = 2 := by
      rw [hDQ_eq]
      let fDK : D →* Q := (QuotientGroup.mk' K).comp D.subtype
      have hker_fDK : K.subgroupOf D = fDK.ker := by
        ext x; rw [Subgroup.mem_subgroupOf, MonoidHom.mem_ker]
        exact (QuotientGroup.eq_one_iff x.1).symm
      have hrange_fDK : fDK.range = D.map (QuotientGroup.mk' K) := by
        ext q; rw [MonoidHom.mem_range, Subgroup.mem_map]
        exact ⟨fun ⟨x, hx⟩ ↦ ⟨x.1, x.2, hx⟩,
          fun ⟨x, hxD, hxq⟩ ↦ ⟨⟨x, hxD⟩, hxq⟩⟩
      let eDK : (D ⧸ K.subgroupOf D) ≃* D.map (QuotientGroup.mk' K) :=
        (QuotientGroup.quotientMulEquivOfEq hker_fDK).trans
          ((QuotientGroup.quotientKerEquivRange fDK).trans (MulEquiv.subgroupCongr hrange_fDK))
      rw [← Nat.card_congr eDK.toEquiv, hDK_card]
    have hDQ_center : commutator Q ≤ Subgroup.center Q :=
      normal_le_center_of_card_eq_prime hQ_p (commutator Q) hcard_DQ
    have hcomm_sq_one : ∀ x y : Q, ⁅x, y⁆ ^ 2 = 1 := fun x y ↦
      congrArg Subtype.val (hcard_DQ ▸ pow_card_eq_one' (x := (⟨⁅x, y⁆, _root_.commutator_def Q ▸
        Subgroup.commutator_mem_commutator (Subgroup.mem_top x) (Subgroup.mem_top y)⟩ :
          commutator Q)))
    have hQ_nt : ∃ γ : Γ, φQ γ ≠ 1 := by
      obtain ⟨γ₁, hγ₁⟩ := hAb_nt; refine ⟨γ₁, fun hQ1 ↦ hγ₁ ?_⟩
      ext q; obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective D q
      have h1 : QuotientGroup.mk (s := K) (φ γ₁ x) = QuotientGroup.mk (s := K) x :=
        (invariantQuotientAut_mk φ K _ γ₁ x).symm.trans
          (DFunLike.congr_fun hQ1 (QuotientGroup.mk x))
      change QuotientGroup.mk (φ γ₁ x) = QuotientGroup.mk x
      exact QuotientGroup.eq.mpr (hKD (QuotientGroup.eq.mp h1))
    have hcard_Ab : Nat.card (P ⧸ D) = 2 ^ k * 2 ^ k := by
      rw [Nat.card_congr eAb.toEquiv, Nat.card_congr Multiplicative.toAdd, Nat.card_prod,
        Nat.card_zmod]
    have hcard_Q : Nat.card Q = 2 * (2 ^ k * 2 ^ k) := by
      let eQAb : (Q ⧸ commutator Q) ≃* (P ⧸ D) :=
        (QuotientGroup.quotientMulEquivOfEq hDQ_eq).trans
          (QuotientGroup.quotientQuotientEquivQuotient K D hKD)
      rw [Subgroup.card_eq_card_quotient_mul_card_subgroup (commutator Q),
        Nat.card_congr eQAb.toEquiv, hcard_Ab, hcard_DQ, mul_comm]
    have hk_eq_one : k = 1 := by
      by_contra hk_ne
      have hk2 : 2 ≤ k := by omega
      have _ : NeZero (2 ^ k) := ⟨by positivity⟩
      have hsq_center : ∀ x : Q, x ^ 2 ∈ Subgroup.center Q := fun x ↦ by
        rw [Subgroup.mem_center_iff]; intro g
        have h1 := commutatorElement_pow_right_of_commutator_le_center hDQ_center g x 2
        rw [hcomm_sq_one] at h1; exact commutatorElement_eq_one_iff_mul_comm.mp h1
      have hmul_pow4 : ∀ x y : Q, (x * y) ^ (2 ^ k) = x ^ (2 ^ k) * y ^ (2 ^ k) := fun x y ↦ by
        have hk_split : 2 ^ k = 2 * 2 ^ (k - 1) := by rw [← pow_succ']; congr 1; omega
        have heven_m : Even (2 ^ (k - 1)) :=
          ⟨2 ^ (k - 2), by rw [← two_mul, ← pow_succ']; congr 1; omega⟩
        rw [hk_split, pow_mul, pow_mul, pow_mul, mul_pow_eq_of_commutator_le_center hDQ_center,
          Nat.choose_two_right, show 2 * (2 - 1) / 2 = 1 by decide, pow_one]
        have hc1 : Commute (x ^ 2) (y ^ 2) := (Subgroup.mem_center_iff.mp (hsq_center x) _).symm
        have hc2 : Commute (x ^ 2 * y ^ 2) ⁅y, x⁆ :=
          Subgroup.mem_center_iff.mp (hDQ_center (_root_.commutator_def Q ▸
            Subgroup.commutator_mem_commutator (Subgroup.mem_top y) (Subgroup.mem_top x))) _
        rw [hc2.mul_pow, hc1.mul_pow]
        obtain ⟨r, hr⟩ := heven_m
        rw [hr, ← two_mul, pow_mul ⁅y, x⁆, hcomm_sq_one, one_pow, mul_one]
      have hpow_mem : ∀ x : Q, x ^ (2 ^ k) ∈ commutator Q := fun x ↦ by
        let eQAb : (Q ⧸ commutator Q) ≃* (P ⧸ D) :=
          (QuotientGroup.quotientMulEquivOfEq hDQ_eq).trans
            (QuotientGroup.quotientQuotientEquivQuotient K D hKD)
        have hexp_Ab : eAb (eQAb (QuotientGroup.mk' (commutator Q) x)) ^ (2 ^ k) = 1 := by
          set z := (eAb (eQAb (QuotientGroup.mk' (commutator Q) x))).toAdd
          change (Multiplicative.ofAdd z) ^ (2 ^ k) = 1; rw [← ofAdd_nsmul]
          have hz : (2 ^ k) • z = 0 := Prod.ext
            (by change (2 ^ k) • z.1 = 0; simp [nsmul_eq_mul])
            (by change (2 ^ k) • z.2 = 0; simp [nsmul_eq_mul])
          rw [hz, ofAdd_zero]
        have hq1 : QuotientGroup.mk (s := commutator Q) (x ^ (2 ^ k)) = 1 := by
          change QuotientGroup.mk' (commutator Q) (x ^ (2 ^ k)) = 1; rw [map_pow]
          exact eQAb.injective (eAb.injective (by rw [map_pow, map_pow, hexp_Ab, map_one, map_one]))
        exact (QuotientGroup.eq_one_iff _).mp hq1
      let fPow : Q →* commutator Q :=
        { toFun := fun x ↦ ⟨x ^ (2 ^ k), hpow_mem x⟩
          map_one' := Subtype.ext (one_pow _)
          map_mul' := fun x y ↦ Subtype.ext (hmul_pow4 x y) }
      have hfPow_surj : Function.Surjective fPow := by
        rcases (Nat.dvd_prime Nat.prime_two).mp
            (hcard_DQ ▸ Subgroup.card_subgroup_dvd_card fPow.range) with h1 | h2
        · exfalso
          have hbot : fPow.range = ⊥ := Subgroup.eq_bot_of_card_eq _ h1
          have hall : ∀ x : Q, x ^ (2 ^ k) = 1 := fun x ↦ by
            have hx_rng : fPow x ∈ fPow.range := ⟨x, rfl⟩
            rw [hbot, Subgroup.mem_bot] at hx_rng
            exact congrArg Subtype.val hx_rng
          have hle := natCard_le_sq_of_isMetacyclic_forall_pow_eq_one (one_le_pow₀ (by decide)) hall
          rw [hcard_Q] at hle; have hpos : 0 < 2 ^ k * 2 ^ k := by positivity
          omega
        · rw [← MonoidHom.range_eq_top]; exact Subgroup.eq_top_of_card_eq _ (h2.trans hcard_DQ.symm)
      have hker_idx : fPow.ker.index = 2 := by
        rw [Subgroup.index_ker, MonoidHom.range_eq_top.mpr hfPow_surj, Subgroup.card_top, hcard_DQ]
      have hker_inv : ∀ γ : Γ, fPow.ker.map (φQ γ).toMonoidHom = fPow.ker := fun γ ↦ by
        ext y; simp only [Subgroup.mem_map, MonoidHom.mem_ker, fPow, MonoidHom.coe_mk,
          OneHom.coe_mk, Subtype.ext_iff, Subgroup.coe_one]
        refine ⟨?_, fun hy ↦ ⟨(φQ γ).symm y, ?_, (φQ γ).apply_symm_apply y⟩⟩
        · rintro ⟨x, hx, rfl⟩; rw [← map_pow, hx, map_one]
        · rw [← map_pow, hy, map_one]
      obtain ⟨γ₁, hγ₁⟩ := hQ_nt
      exact hγ₁ (index_two_invariant_line_blocks_coprime_action hQ_p φQ hcop
        fPow.ker hker_idx hker_inv γ₁)
    subst hk_eq_one
    have hK_bot : K = ⊥ := by
      by_contra hK_ne
      have _ : IsCyclic K := isCyclic_of_injective (Subgroup.inclusion hKD)
        (Subgroup.inclusion_injective hKD)
      have _ : Nontrivial K := (Subgroup.nontrivial_iff_ne_bot K).mpr hK_ne
      have hK_p : IsPGroup 2 K := hP.to_subgroup K
      let L : Subgroup P := (frattini K).map K.subtype
      have _ : L.Normal := ConjAct.normal_of_characteristic_of_normal
      have hLK : L ≤ K := Subgroup.map_subtype_le (frattini K)
      have hcard_KL : Nat.card (K ⧸ L.subgroupOf K) = 2 := by
        have hsubL : L.subgroupOf K = frattini K := by ext x; simp [L, Subgroup.mem_subgroupOf]
        have hrankK : Group.rank K = 1 := Group.isCyclic_iff_rank_eq_one.mp inferInstance
        rw [hsubL, hK_p.natCard_quotient_frattini_eq_pow_rank, hrankK, pow_one]
      let R := P ⧸ L
      have hR_p : IsPGroup 2 R := hP.to_quotient L
      have hcard_R : Nat.card R = 16 := by
        have hKL_eq : Nat.card K = 2 * Nat.card L := by
          have hmul := Subgroup.card_eq_card_quotient_mul_card_subgroup (L.subgroupOf K)
          rwa [hcard_KL, Nat.card_congr (Subgroup.subgroupOfEquivOfLe hLK).toEquiv] at hmul
        have hPK : Nat.card P = 8 * Nat.card K := by
          have hmul := Subgroup.card_eq_card_quotient_mul_card_subgroup K
          simpa [Q, hcard_Q] using hmul
        have hPL : Nat.card P = Nat.card R * Nat.card L :=
          Subgroup.card_eq_card_quotient_mul_card_subgroup L
        have hposL : 0 < Nat.card L := Nat.card_pos
        nlinarith
      have _ : Group.IsMetacyclic R :=
        Group.IsMetacyclic.of_surjective (QuotientGroup.mk' L) (QuotientGroup.mk'_surjective L)
      have hDR_eq : commutator R = D.map (QuotientGroup.mk' L) :=
        (map_commutator_surjective (QuotientGroup.mk'_surjective L)).symm
      let eRAb : (R ⧸ commutator R) ≃* Multiplicative (ZMod 2 × ZMod 2) :=
        (QuotientGroup.quotientMulEquivOfEq hDR_eq).trans <|
          (QuotientGroup.quotientQuotientEquivQuotient L D (hLK.trans hKD)).trans eAb
      have hcard_RAb : Nat.card (R ⧸ commutator R) = 4 := by
        rw [Nat.card_congr eRAb.toEquiv, Nat.card_congr Multiplicative.toAdd, Nat.card_prod,
          Nat.card_zmod]
      have hΦR_le_DR : frattini R ≤ commutator R := by
        rw [hR_p.frattini_le_iff]
        have _ : IsMulCommutative (R ⧸ commutator R) :=
          Subgroup.Normal.quotient_commutative_iff_commutator_le.mpr le_rfl
        refine ⟨inferInstance, fun q ↦ eRAb.injective ?_⟩
        rw [map_pow, map_one]
        set w := (eRAb q).toAdd
        have hw : (2 : ℕ) • w = 0 := Prod.ext
          (by rw [Prod.smul_fst, nsmul_eq_mul, ZMod.natCast_self, zero_mul]; rfl)
          (by rw [Prod.smul_snd, nsmul_eq_mul, ZMod.natCast_self, zero_mul]; rfl)
        change (Multiplicative.ofAdd w) ^ 2 = 1; rw [← ofAdd_nsmul, hw, ofAdd_zero]
      have hΦR_eq_DR : frattini R = commutator R := by
        have hcard_V : Nat.card (R ⧸ frattini R) ≤ 4 :=
          Nat.le_of_dvd (by decide) (by
            rw [hR_p.natCard_quotient_frattini_eq_pow_rank]
            exact Nat.pow_dvd_pow 2 (rank_le_two_of_metacyclic_pGroup Nat.prime_two hR_p))
        have hmul1 : Nat.card R = Nat.card (R ⧸ frattini R) * Nat.card (frattini R) :=
          Subgroup.card_eq_card_quotient_mul_card_subgroup (frattini R)
        have hmul2 : Nat.card R = Nat.card (R ⧸ commutator R) * Nat.card (commutator R) :=
          Subgroup.card_eq_card_quotient_mul_card_subgroup (commutator R)
        rw [hcard_R] at hmul1 hmul2; rw [hcard_RAb] at hmul2
        have hpos_V : 0 < Nat.card (R ⧸ frattini R) := Nat.card_pos
        exact Subgroup.eq_of_le_of_card_ge hΦR_le_DR (by nlinarith)
      obtain ⟨NR, hNR_norm, hNR_cyc, hQNR_cyc⟩ :=
        Group.IsMetacyclic.exists_normal_isCyclic_quotient (G := R)
      have _ := hNR_norm; have _ := hNR_cyc; have _ := hQNR_cyc
      have hncR : ¬ IsCyclic R := fun _ ↦ by
        have _ : IsMulCommutative R := ⟨⟨IsCyclic.commGroup.mul_comm⟩⟩
        have h4 := hcard_RAb
        rw [commutator_eq_bot_of_comm,
          Nat.card_congr (QuotientGroup.quotientBot (G := R)).toEquiv, hcard_R] at h4; omega
      have hDR_le_NR : commutator R ≤ NR :=
        Subgroup.Normal.quotient_commutative_iff_commutator_le.mp ⟨⟨IsCyclic.commGroup.mul_comm⟩⟩
      have hNR_idx : NR.index = 2 := by
        have hΦ_le_NR : frattini R ≤ NR := hΦR_eq_DR.trans_le hDR_le_NR
        have hquot_dvd : NR.index ∣ 2 := by
          obtain ⟨g, hg⟩ := isCyclic_iff_exists_zpowers_eq_top.mp hQNR_cyc
          obtain ⟨r, rfl⟩ := QuotientGroup.mk'_surjective NR g
          have hr2 : (QuotientGroup.mk' NR r) ^ 2 = 1 := by
            rw [← map_pow]
            apply (QuotientGroup.eq_one_iff (r ^ 2)).mpr
            apply hΦ_le_NR
            rw [← QuotientGroup.eq_one_iff (N := frattini R) (r ^ 2)]
            change (QuotientGroup.mk (s := frattini R) r) ^ 2 = 1
            exact hR_p.mk_quotient_frattini_pow_eq_one r
          rw [Subgroup.index_eq_card, ← Subgroup.card_top (G := R ⧸ NR), ← hg, Nat.card_zpowers]
          exact orderOf_dvd_of_pow_eq_one hr2
        rcases (Nat.dvd_prime Nat.prime_two).mp hquot_dvd with h1 | h2
        · exfalso
          exact hncR ((MulEquiv.subgroupCongr (Subgroup.index_eq_one.mp h1) |>.trans
            Subgroup.topEquiv).isCyclic.mp hNR_cyc)
        · exact h2
      have hcard_DR : Nat.card (commutator R) = 4 := by
        have hmul := Subgroup.card_eq_card_quotient_mul_card_subgroup (commutator R)
        rw [hcard_R, hcard_RAb] at hmul; omega
      have hL_inv : ∀ γ : Γ, L.map (φ γ).toMonoidHom = L := fun γ ↦ by
        let αγ : MulAut K := ((φ γ).subgroupMap K).trans (MulEquiv.subgroupCongr (hK_inv (φ γ)))
        have hΦK_inv := characteristic_map_eq (frattini K) αγ
        ext y; rw [Subgroup.mem_map]; refine ⟨?_, ?_⟩
        · rintro ⟨x, hx, rfl⟩; obtain ⟨u, hu, rfl⟩ := (show x ∈ (frattini K).map K.subtype from hx)
          exact ⟨αγ u, hΦK_inv ▸ ⟨u, hu, rfl⟩, rfl⟩
        · intro hy; obtain ⟨v, hv, rfl⟩ := (show y ∈ (frattini K).map K.subtype from hy)
          obtain ⟨u, hu, huv⟩ := hΦK_inv.symm ▸ hv
          exact ⟨u.1, ⟨u, hu, rfl⟩, congrArg Subtype.val huv⟩
      let φR : Γ →* MulAut R := invariantQuotientAut φ L hL_inv
      have kill_by_center_quotient :
          Nonempty ((R ⧸ Subgroup.center R) ≃* DihedralGroup 4) →
          Subgroup.center R ≤ commutator R → False := by
        rintro ⟨eRZR⟩ hZR_le_DR
        let ZR := Subgroup.center R
        let φZR : Γ →* MulAut (R ⧸ ZR) :=
          invariantQuotientAut φR ZR (fun γ ↦ characteristic_map_eq ZR (φR γ))
        have hcard_aut : Nat.card (MulAut (R ⧸ ZR)) = 2 ^ 3 := by
          rw [Nat.card_congr (MulAut.congr eRZR).toEquiv, natCard_mulAut_dihedralGroup_four]; rfl
        obtain ⟨γ₁, hγ₁⟩ := hAb_nt; apply hγ₁
        have hφZR1 : φZR γ₁ = 1 := orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes
          (hcop.pow_right 3) ((orderOf_map_dvd φZR γ₁).trans (orderOf_dvd_natCard γ₁))
          (hcard_aut ▸ orderOf_dvd_natCard (φZR γ₁)))
        ext q; obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective D q
        have h1 : QuotientGroup.mk (s := ZR) (φR γ₁ (QuotientGroup.mk x)) =
            QuotientGroup.mk (s := ZR) (QuotientGroup.mk x) :=
          (invariantQuotientAut_mk φR ZR _ γ₁ (QuotientGroup.mk x)).symm.trans
            (DFunLike.congr_fun hφZR1 (QuotientGroup.mk (QuotientGroup.mk x)))
        have hmemDR : QuotientGroup.mk' L ((φ γ₁ x)⁻¹ * x) ∈ D.map (QuotientGroup.mk' L) := by
          rw [map_mul, map_inv]; exact hDR_eq ▸ hZR_le_DR (QuotientGroup.eq.mp h1)
        obtain ⟨d, hd, hd_eq⟩ := hmemDR
        have hdL : d * (d⁻¹ * ((φ γ₁ x)⁻¹ * x)) ∈ D :=
          mul_mem hd ((hLK.trans hKD) (QuotientGroup.eq.mp hd_eq))
        change QuotientGroup.mk (φ γ₁ x) = QuotientGroup.mk x
        exact QuotientGroup.eq.mpr (by simpa using hdL)
      have map_Z : ∀ {H : Type} [Group H] (e : R ≃* H),
          (Subgroup.center R).map (e : R →* H) = Subgroup.center H := fun e ↦ by
        ext y; rw [Subgroup.mem_map, Subgroup.mem_center_iff]; refine ⟨?_, ?_⟩
        · rintro ⟨x, hx, rfl⟩ g; obtain ⟨x', rfl⟩ := e.surjective g
          change e x' * e x = e x * e x'
          rw [← map_mul, ← map_mul, Subgroup.mem_center_iff.mp hx x']
        · exact fun hy ↦ ⟨e.symm y, Subgroup.mem_center_iff.mpr fun x' ↦ e.injective
            (by rw [map_mul, map_mul, e.apply_symm_apply, hy (e x')]), e.apply_symm_apply y⟩
      rcases IsPGroup.nonempty_mulEquiv_of_card_two_pow_of_index_eq_two
          (show Nat.card R = 2 ^ 4 from hcard_R) hncR hNR_idx with
        ⟨⟨e1⟩⟩ | ⟨_, ⟨e2⟩⟩ | ⟨_, ⟨e3⟩⟩ | ⟨_, ⟨e4⟩⟩ | ⟨_, ⟨e5⟩⟩
      · have _ : IsMulCommutative R :=
          ⟨⟨fun a b ↦ e1.injective (by rw [map_mul, map_mul, mul_comm])⟩⟩
        rw [commutator_eq_bot_of_comm, Subgroup.card_bot] at hcard_DR; omega
      · have hmap := map_commutator_surjective (f := e2.toMonoidHom) e2.surjective
        have heq := Nat.card_congr
          ((commutator R).equivMapOfInjective e2.toMonoidHom e2.injective).toEquiv
        rw [hmap, ModularMaximalCyclicGroup.natCard_commutator Nat.prime_two 1] at heq; omega
      · have hcard_aut : Nat.card (MulAut R) = 2 ^ 5 := by
          rw [Nat.card_congr (MulAut.congr e3).toEquiv,
            DihedralGroup.natCard_mulAut (by decide : 3 ≤ 2 ^ (4 - 1))]; decide
        obtain ⟨γ₁, hγ₁⟩ := hAb_nt; apply hγ₁
        have hφR1 : φR γ₁ = 1 := orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes
          (hcop.pow_right 5) ((orderOf_map_dvd φR γ₁).trans (orderOf_dvd_natCard γ₁))
          (hcard_aut ▸ orderOf_dvd_natCard (φR γ₁)))
        ext q; obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective D q
        have h1 : QuotientGroup.mk (s := L) (φ γ₁ x) = QuotientGroup.mk (s := L) x :=
          (invariantQuotientAut_mk φ L _ γ₁ x).symm.trans
            (DFunLike.congr_fun hφR1 (QuotientGroup.mk x))
        change QuotientGroup.mk (φ γ₁ x) = QuotientGroup.mk x
        exact QuotientGroup.eq.mpr ((hLK.trans hKD) (QuotientGroup.eq.mp h1))
      · let e4' : R ≃* QuaternionGroup 4 := e4
        refine kill_by_center_quotient
          ⟨(QuotientGroup.congr _ _ e4' (map_Z e4')).trans
            (QuaternionGroup.quotientCenterMulEquiv (by decide : 2 ≤ 4))⟩ fun z hz ↦ ?_
        have hz' : e4' z ∈ Subgroup.center (QuaternionGroup 4) := map_Z e4' ▸ ⟨z, hz, rfl⟩
        rw [QuaternionGroup.center_eq_zpowers_a (by decide : 2 ≤ 4)] at hz'
        have hle_comm : Subgroup.zpowers (QuaternionGroup.a (4 : ZMod 8)) ≤
            commutator (QuaternionGroup 4) := by
          rw [QuaternionGroup.commutator_eq_zpowers_a_two, Subgroup.zpowers_le]
          exact ⟨2, by decide⟩
        have hz_comm : e4' z ∈ (commutator R).map e4'.toMonoidHom := by
          rw [map_commutator_surjective e4'.surjective]; exact hle_comm hz'
        obtain ⟨c, hc, hcz⟩ := hz_comm; exact e4'.injective hcz ▸ hc
      · let e5' : R ≃* SemidihedralGroup 0 := e5
        have eSD : SemidihedralGroup 0 ⧸ Subgroup.center (SemidihedralGroup 0) ≃* DihedralGroup 4 :=
          (QuotientGroup.quotientMulEquivOfEq (SemidihedralGroup.ker_toDihedralHom 0).symm).trans
            (QuotientGroup.quotientKerEquivOfSurjective (SemidihedralGroup.toDihedralHom 0)
              fun g ↦ by
                rcases g with j | j
                · refine ⟨SemidirectProduct.inl (Multiplicative.ofAdd (j.val : ZMod 8)), ?_⟩
                  rw [SemidihedralGroup.toDihedralHom_inl, map_natCast, ZMod.natCast_zmod_val]
                · refine ⟨⟨Multiplicative.ofAdd (-(j.val : ZMod 8)), Multiplicative.ofAdd 1⟩, ?_⟩
                  rw [SemidihedralGroup.toDihedralHom_mk_ofAdd_one, map_neg, neg_neg, map_natCast,
                    ZMod.natCast_zmod_val])
        refine kill_by_center_quotient
          ⟨(QuotientGroup.congr _ _ e5' (map_Z e5')).trans eSD⟩ fun z hz ↦ ?_
        have hz' : e5' z ∈ Subgroup.center (SemidihedralGroup 0) := map_Z e5' ▸ ⟨z, hz, rfl⟩
        rw [SemidihedralGroup.center_eq_zpowers] at hz'
        have hle_comm : Subgroup.zpowers
            (SemidirectProduct.inl (Multiplicative.ofAdd ((2 : ZMod 8) ^ 2)) :
              SemidihedralGroup 0) ≤ commutator (SemidihedralGroup 0) := by
          rw [SemidihedralGroup.commutator_eq_zpowers, Subgroup.zpowers_le,
            SplitMetacyclicGroup.mem_zpowers_inl_ofAdd_iff]; exact ⟨2, rfl⟩
        have hz_comm : e5' z ∈ (commutator R).map e5'.toMonoidHom := by
          rw [map_commutator_surjective e5'.surjective]; exact hle_comm hz'
        obtain ⟨c, hc, hcz⟩ := hz_comm; exact e5'.injective hcz ▸ hc
    have hcardP8 : Nat.card P = 8 := by
      have hmul : Nat.card P = Nat.card Q * Nat.card K :=
        Subgroup.card_eq_card_quotient_mul_card_subgroup K
      have hQ8 : Nat.card Q = 8 := hcard_Q
      rw [hQ8, hK_bot, Subgroup.card_bot, mul_one] at hmul; exact hmul
    obtain ⟨NP, hNP_norm, hNP_cyc, hQNP_cyc⟩ :=
      Group.IsMetacyclic.exists_normal_isCyclic_quotient (G := P)
    have _ := hNP_norm; have _ := hNP_cyc; have _ := hQNP_cyc
    have hNP_idx : NP.index = 2 := by
      have hdvd_idx : NP.index ∣ 2 ^ 3 := (show Nat.card P = 2 ^ 3 from hcardP8) ▸ NP.index_dvd_card
      obtain ⟨j, _, hj_eq⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd_idx
      interval_cases j
      · exfalso
        exact hnot_cyc ((MulEquiv.subgroupCongr (Subgroup.index_eq_one.mp hj_eq) |>.trans
          Subgroup.topEquiv).isCyclic.mp hNP_cyc)
      · exact hj_eq
      · exfalso
        have hcardNP : Nat.card NP = 2 := by
          have hmul := NP.card_mul_index; rw [hj_eq, hcardP8] at hmul; omega
        have hker_Z : (QuotientGroup.mk' NP).ker ≤ Subgroup.center P := by
          rw [QuotientGroup.ker_mk']; exact normal_le_center_of_card_eq_prime hP NP hcardNP
        exact hcomm
          ((QuotientGroup.mk' NP).isMulCommutative_of_isCyclic_of_ker_le_center hker_Z)
      · exfalso
        have hcardNP : Nat.card NP = 1 := by
          have hmul := NP.card_mul_index; rw [hj_eq, hcardP8] at hmul; omega
        have hbot : NP = ⊥ := Subgroup.eq_bot_of_card_eq _ hcardNP
        exact hnot_cyc ((QuotientGroup.quotientBot (G := P)).isCyclic.mp
          ((QuotientGroup.quotientMulEquivOfEq hbot).isCyclic.mp hQNP_cyc))
    rcases IsPGroup.nonempty_mulEquiv_of_card_two_pow_of_index_eq_two
        (show Nat.card P = 2 ^ 3 from hcardP8) hnot_cyc hNP_idx with
      ⟨⟨e1⟩⟩ | ⟨hn4, _⟩ | ⟨_, ⟨e3⟩⟩ | ⟨_, ⟨e4⟩⟩ | ⟨hn4, _⟩
    · exfalso; exact hcomm ⟨⟨fun a b ↦ e1.injective (by rw [map_mul, map_mul, mul_comm])⟩⟩
    · omega
    · exfalso
      let e3' : P ≃* DihedralGroup 4 := e3
      have hcard_aut : Nat.card (MulAut P) = 2 ^ 3 := by
        rw [Nat.card_congr (MulAut.congr e3').toEquiv, natCard_mulAut_dihedralGroup_four]; rfl
      exact hγ₀_ne (orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes (hcop.pow_right 3)
        ((orderOf_map_dvd φ γ₀).trans (orderOf_dvd_natCard γ₀))
        (hcard_aut ▸ orderOf_dvd_natCard (φ γ₀))))
    · exact ⟨e4⟩
    · omega

end TauCeti.Algebra.SchacherSonnProof
