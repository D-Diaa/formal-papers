module

public import PaperLib.Combinatorics.SimpleGraph.OneFactorization.StarterIso

import Mathlib.Algebra.Ring.GeomSum
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.LinearAlgebra.SymplecticGroup
import Mathlib.Tactic.Linarith

/-!
# Exclusion of 2-Transitive Automorphism Groups for Perfect Starter 1-Factorizations

While `PaperLib.ZMod.IsStarter.areIsomorphicFactorizations_iff_exists_scale` and
`PaperLib.ZMod.IsStarter.not_areIsomorphicFactorizations_of_perfect` establish isomorphism rigidity
and multiplier non-isomorphism unconditionally under standard Lean axioms, it remains a basic
structural question whether the automorphism group
`PaperLib.SimpleGraph.factorizationAutGroup hS.factor` of a perfect starter $1$-factorization can
ever act $2$-transitively on `Option (ZMod n)` (without any external degree restriction such as
`n ≠ 27` or `¬ PaperLib.Nat.IsCameronPraegerNonAltDegree (n + 1)`).

This module establishes the unconditional exclusion of $2$-transitive automorphism groups for
admissible multiplier pairs of perfect starter $1$-factorizations, cleanly separating three (under
standard Lean axioms) obstructions from the final Cameron–Praeger corollary:

1. **Prime-power exclusion (under standard Lean axioms)**:
   - `PaperLib.ZMod.not_isPrimePow_of_admissible_mul_sub_one_not_isUnit`: if `a, b : (ZMod n)ˣ`
     generate admissible multiplier subgroups with `a * b ≠ 1` and
     `¬ IsUnit ((a * b : ZMod n) - 1)`, then `¬ IsPrimePow n`.
2. **Affine $2$-transitive exclusion (under standard Lean axioms)**:
   - `PaperLib.MulAction.IsAffineTwoTransitive.isTwoPretransitive`: every affine $2$-transitive
     action is $2$-pretransitive.
   - `PaperLib.ZMod.IsStarter.not_isAffineTwoTransitive_autGroup_of_perfect`: for `5 ≤ n`, the
     automorphism group of a starter-induced perfect $1$-factorization of
     `⊤ : SimpleGraph (Option (ZMod n))` is never affine $2$-transitive.
3. **Order lower bounds for higher projective and symplectic socles (in Lean with standard
   axioms)**:
   - `PaperLib.Matrix.mul_sub_one_mul_sub_two_lt_natCard_psl`: for `3 ≤ d` and
     `q : TauCeti.PrimePower` with `m = (q.card ^ d - 1) / (q.card - 1)` even,
     `m * (m - 1) * (m - 2) < Nat.card (PSL(d, GaloisField q.p q.exponent))`.
   - `PaperLib.Matrix.mul_sub_one_mul_sub_two_lt_natCard_symplecticGroup`: for `4 ≤ k` and
     `m = 2 ^ (k - 1) * (2 ^ k ± 1)`,
     `m * (m - 1) * (m - 2) < Nat.card (symplecticGroup (Fin k) (ZMod 2))`.
4. **Exclusion of $2$-transitive automorphism groups (`@[megatheorem_corollary]`)**:
   - `PaperLib.ZMod.IsStarter.not_isTwoPretransitive_autGroup_of_perfect` and
     `PaperLib.ZMod.IsStarter.not_isTwoPretransitive_autGroup_of_perfect_of_one_lt_gcd`: under an
     incompatible multiplier pair `(a, b)` for perfect starter $1$-factorizations `S_a, S_b`,
     `PaperLib.SimpleGraph.factorizationAutGroup hSa.factor` is not $2$-pretransitive on
     `Option (ZMod n)`.
-/

public section

/-! ### standard Lean axioms Prime-Power Exclusion -/

namespace PaperLib.ZMod

open _root_.ZMod

/-- If `a, b : (ZMod n)ˣ` generate admissible multiplier subgroups of `(ZMod n)ˣ` with `a * b ≠ 1`
and `¬ IsUnit (((a * b : (ZMod n)ˣ) : ZMod n) - 1)`, then `n` is not a prime power. -/
theorem not_isPrimePow_of_admissible_mul_sub_one_not_isUnit {n : ℕ} [NeZero n]
    {a b : (ZMod n)ˣ}
    (ha : IsAdmissibleMultiplier (Subgroup.zpowers a))
    (hb : IsAdmissibleMultiplier (Subgroup.zpowers b))
    (hab_ne : a * b ≠ 1)
    (hab_nu : ¬ IsUnit (((a * b : (ZMod n)ˣ) : ZMod n) - 1)) :
    ¬ IsPrimePow n := by
  rintro ⟨p, k, hp', hk, hpk⟩
  have hp : p.Prime := Nat.prime_iff.mpr hp'
  have hpn : p ∣ n := hpk ▸ dvd_pow_self p (by omega)
  have hpow : ∀ {x : (ZMod n)ˣ}, IsAdmissibleMultiplier (Subgroup.zpowers x) →
      x ^ (p - 1) = 1 := by
    intro x hx
    obtain ⟨t, ht⟩ := hx.card_dvd_prime_sub_one hp hpn
    have hcard : (⟨x, Subgroup.mem_zpowers x⟩ : Subgroup.zpowers x) ^
        Nat.card (Subgroup.zpowers x) = 1 := by
      rw [Nat.card_eq_fintype_card]; exact pow_card_eq_one
    have hxd : x ^ Nat.card (Subgroup.zpowers x) = 1 := by
      simpa only [SubmonoidClass.coe_pow, OneMemClass.coe_one] using congrArg Subtype.val hcard
    rw [ht, pow_mul, hxd, one_pow]
  set u : (ZMod n)ˣ := a * b
  have hu_pow : u ^ (p - 1) = 1 := by
    rw [mul_pow, hpow ha, hpow hb, one_mul]
  have hcast_u : _root_.ZMod.castHom hpn (ZMod p) (u : ZMod n) = 1 := by
    by_contra hne
    apply hab_nu
    rw [isUnit_sub_one_iff_forall_prime_dvd (Nat.pos_of_ne_zero (NeZero.ne n))]
    intro q hq hqn
    have hqp : q = p :=
      (Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow (hpk.symm ▸ hqn))
    subst hqp
    exact hne
  let m : ℕ := (u : ZMod n).val
  let d : ℤ := (m : ℤ) - 1
  have hm_cast : ((m : ℕ) : ZMod n) = (u : ZMod n) := _root_.ZMod.natCast_zmod_val _
  have hd_cast : (d : ZMod n) = (u : ZMod n) - 1 := by
    simp [d, hm_cast]
  have hn_dvd_pow : (n : ℤ) ∣ (1 + d) ^ (p - 1) - 1 := by
    rw [← _root_.ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [show (1 : ZMod n) + (d : ZMod n) = (u : ZMod n) by rw [hd_cast]; ring]
    have hval : ((u : ZMod n) ^ (p - 1)) = 1 := by
      simpa [Units.val_pow_eq_pow_val] using congrArg Units.val hu_pow
    rw [hval, sub_self]
  let S : ℤ := ∑ i ∈ Finset.range (p - 1), (1 + d) ^ i
  have hgeom : S * d = (1 + d) ^ (p - 1) - 1 := by
    have h := geom_sum_mul (1 + d) (p - 1)
    simpa [S, add_sub_cancel_left] using h
  have hpk_dvd : (p : ℤ) ^ k ∣ S * d := by
    have hcast : ((p ^ k : ℕ) : ℤ) = (p : ℤ) ^ k := by push_cast; rfl
    rw [← hcast, hpk, hgeom]
    exact hn_dvd_pow
  have h1d_mod_p : ((1 + d : ℤ) : ZMod p) = 1 := by
    have h1 : _root_.ZMod.castHom hpn (ZMod p) ((m : ℕ) : ZMod n) = 1 := by rwa [hm_cast]
    rw [map_natCast] at h1
    simpa [d] using h1
  have hS_mod_p : (S : ZMod p) = ((p - 1 : ℕ) : ZMod p) := by
    simp only [S, Int.cast_sum, Int.cast_pow, h1d_mod_p, one_pow, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul, mul_one]
  have hnot_p_dvd_S : ¬ ((p : ℤ) ∣ S) := by
    intro hpS
    have hS0 : (S : ZMod p) = 0 := (_root_.ZMod.intCast_zmod_eq_zero_iff_dvd S p).mpr hpS
    rw [hS_mod_p, _root_.ZMod.natCast_eq_zero_iff] at hS0
    exact Nat.not_dvd_of_pos_of_lt (by have := hp.two_le; omega)
      (by have := hp.two_le; omega) hS0
  have hcop : IsCoprime ((p : ℤ) ^ k) S :=
    ((Nat.prime_iff_prime_int.mp hp).coprime_iff_not_dvd.mpr hnot_p_dvd_S).pow_left
  have hpk_dvd_d : (p : ℤ) ^ k ∣ d := hcop.dvd_of_dvd_mul_left hpk_dvd
  have hn_dvd_d : (n : ℤ) ∣ d := by
    rw [← hpk]; simpa using hpk_dvd_d
  have hd0 : (d : ZMod n) = 0 := (_root_.ZMod.intCast_zmod_eq_zero_iff_dvd d n).mpr hn_dvd_d
  rw [hd_cast] at hd0
  exact hab_ne (Units.ext (sub_eq_zero.mp hd0))

end PaperLib.ZMod

/-! ### standard Lean axioms Exclusion of Affine 2-Transitive Automorphism Groups -/

namespace PaperLib.MulAction

open _root_.MulAction

/-- Every affine $2$-transitive permutation action is $2$-pretransitive. -/
theorem IsAffineTwoTransitive.isTwoPretransitive {G Ω : Type*} [Group G] [MulAction G Ω]
    (haff : IsAffineTwoTransitive G Ω) : IsMultiplyPretransitive G Ω 2 := by
  obtain ⟨p, d, G₀, _, _, _, _, _, _, hG₀_trans, φ, e, heq, _⟩ := haff
  rw [_root_.MulAction.is_two_pretransitive_iff]
  intro x y x' y' hxy hx'y'
  have hu : e y - e x ≠ 0 := sub_ne_zero.mpr fun h ↦ hxy (e.injective h.symm)
  have hw : e y' - e x' ≠ 0 := sub_ne_zero.mpr fun h ↦ hx'y' (e.injective h.symm)
  obtain ⟨g₀, hg₀⟩ := hG₀_trans (e y - e x) (e y' - e x') hu hw
  let v : Fin d → ZMod p := e x' - g₀.1 (e x)
  let f := affineSemidirectMulEquiv (ZMod p) (Fin d → ZMod p) G₀ ⟨Multiplicative.ofAdd v, g₀⟩
  refine ⟨φ.symm f, e.injective ?_, e.injective ?_⟩
  · rw [heq, φ.apply_symm_apply]
    simp only [f, coe_affineSemidirectMulEquiv_apply, affineSemidirectToAGL_apply, toAdd_ofAdd,
      v, sub_add_cancel]
  · rw [heq, φ.apply_symm_apply]
    have hlin : g₀.1 (e y) - g₀.1 (e x) = e y' - e x' := by
      rw [← map_sub, hg₀]
    simp only [f, coe_affineSemidirectMulEquiv_apply, affineSemidirectToAGL_apply, toAdd_ofAdd, v]
    rw [sub_add_eq_add_sub, add_sub_assoc, add_comm (e x'), hlin, sub_add_cancel]

end PaperLib.MulAction

namespace PaperLib.ZMod

open _root_.ZMod

private lemma two_dvd_of_dvd_two_pow_of_ne_one {a d : ℕ} (ha : a ∣ 2 ^ d) (ha1 : a ≠ 1) :
    2 ∣ a := by
  obtain ⟨k, _, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp ha
  rcases k with _ | k
  · exact absurd rfl ha1
  · exact ⟨2 ^ k, by rw [pow_succ']⟩

/-- **Under standard Lean axioms, exclusion of affine $2$-transitive automorphism groups for
perfect starter factorizations**: for `5 ≤ n`, if a starter `S` in `ZMod n` induces a perfect
`1`-factorization of `⊤ : SimpleGraph (Option (ZMod n))`, then
`PaperLib.SimpleGraph.factorizationAutGroup hS.factor` is not affine $2$-transitive on
`Option (ZMod n)`. -/
theorem IsStarter.not_isAffineTwoTransitive_autGroup_of_perfect {n : ℕ} [NeZero n] (hn : 5 ≤ n)
    {S : Finset (Sym2 (ZMod n))} (hS : IsStarter S)
    (hperf : PaperLib.SimpleGraph.IsPerfectOneFactorization
      (⊤ : SimpleGraph (Option (ZMod n))) hS.factor) :
    ¬ PaperLib.MulAction.IsAffineTwoTransitive
        (PaperLib.SimpleGraph.factorizationAutGroup hS.factor) (Option (ZMod n)) := by
  classical
  intro haff
  have h2 : _root_.MulAction.IsMultiplyPretransitive
      (PaperLib.SimpleGraph.factorizationAutGroup hS.factor) (Option (ZMod n)) 2 :=
    PaperLib.MulAction.IsAffineTwoTransitive.isTwoPretransitive haff
  have hcomm := haff.isMulCommutative_socle
  obtain ⟨p, d, _, hp, _, hcardV, htrans, _, ⟨eSoc⟩, _, _⟩ := haff
  set G := PaperLib.SimpleGraph.factorizationAutGroup hS.factor
  set N := Subgroup.socle G
  have hcard_opt : Nat.card (Option (ZMod n)) = n + 1 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_option, _root_.ZMod.card]
  have hpd : n + 1 = p ^ d := hcard_opt.symm.trans hcardV
  have hp2 : p = 2 := by
    obtain ⟨r, hr⟩ := hS.odd
    have h2dvd : 2 ∣ p ^ d := ⟨r + 1, by omega⟩
    exact ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp
      (Nat.Prime.dvd_of_dvd_pow Nat.prime_two h2dvd)).symm
  subst hp2
  have hcardN : Nat.card N = 2 ^ d := by
    rw [Nat.card_congr eSoc.toEquiv, Nat.card_eq_fintype_card]
    simp [_root_.ZMod.card]
  have hH_inj : Function.Injective hS.factor :=
    PaperLib.SimpleGraph.IsKFactorization.injective hS.isKFactorization Nat.one_pos
  have hmap_comp : ∀ (σ τ : Equiv.Perm (Option (ZMod n))) (K : SimpleGraph (Option (ZMod n))),
      K.map (σ * τ).toEmbedding = (K.map τ.toEmbedding).map σ.toEmbedding := fun σ τ K ↦ by
    ext x y
    obtain ⟨a, rfl⟩ := (σ * τ).surjective x
    obtain ⟨b, rfl⟩ := (σ * τ).surjective y
    exact (_root_.SimpleGraph.map_adj_apply (f := (σ * τ).toEmbedding) (G := K)).trans
      ((_root_.SimpleGraph.map_adj_apply (f := σ.toEmbedding) (G := K.map τ.toEmbedding)
        (a := τ a) (b := τ b)).trans
        (_root_.SimpleGraph.map_adj_apply (f := τ.toEmbedding) (G := K))).symm
  have hiso_map : ∀ (g : G) (i : ZMod n),
      (hS.factor i).map g.1.toEmbedding =
        hS.factor ((PaperLib.SimpleGraph.IsKFactorization.factorizationIsoOfMemAutGroup
          hS.isKFactorization g.2).indexEquiv i) := fun g i ↦ by
    have h := (PaperLib.SimpleGraph.IsKFactorization.factorizationIsoOfMemAutGroup
      hS.isKFactorization g.2).map_factor_eq i
    rwa [PaperLib.SimpleGraph.IsKFactorization.factorizationIsoOfMemAutGroup_toEquiv] at h
  let ψ : G →* Equiv.Perm (ZMod n) :=
    { toFun := fun g ↦
        (PaperLib.SimpleGraph.IsKFactorization.factorizationIsoOfMemAutGroup
          hS.isKFactorization g.2).indexEquiv
      map_one' := Equiv.ext fun i ↦ hH_inj <| by
        simpa using (hiso_map 1 i).symm
      map_mul' := fun g₁ g₂ ↦ Equiv.ext fun i ↦ hH_inj <| by
        change hS.factor ((PaperLib.SimpleGraph.IsKFactorization.factorizationIsoOfMemAutGroup
            hS.isKFactorization (g₁ * g₂).2).indexEquiv i) =
          hS.factor ((PaperLib.SimpleGraph.IsKFactorization.factorizationIsoOfMemAutGroup
            hS.isKFactorization g₁.2).indexEquiv
            ((PaperLib.SimpleGraph.IsKFactorization.factorizationIsoOfMemAutGroup
              hS.isKFactorization g₂.2).indexEquiv i))
        rw [← hiso_map (g₁ * g₂) i, Subgroup.coe_mul, hmap_comp, hiso_map g₂ i, hiso_map g₁] }
  have hψ_map : ∀ (g : G) (i : ZMod n),
      (hS.factor i).map g.1.toEmbedding = hS.factor (ψ g i) := hiso_map
  -- Find an index `i₀ : ZMod n` fixed by all of `N` using the oddness of `n` and `|N| = 2 ^ d`.
  let : _root_.MulAction N (ZMod n) := _root_.MulAction.compHom (ZMod n) (ψ.comp N.subtype)
  have hex_fix : ∃ i₀ : ZMod n, ∀ s : N, ψ s.1 i₀ = i₀ := by
    by_contra hnofix
    push Not at hnofix
    have h2_orb : ∀ ω : _root_.MulAction.orbitRel.Quotient N (ZMod n),
        2 ∣ Fintype.card (_root_.MulAction.orbit N ω.out) := by
      intro ω
      have hdvd : Fintype.card (_root_.MulAction.orbit N ω.out) ∣ 2 ^ d := by
        rw [← Nat.card_eq_fintype_card, ← hcardN]
        have hbij := Nat.card_congr (_root_.MulAction.orbitEquivQuotientStabilizer N ω.out)
        rw [hbij]
        exact Subgroup.index_dvd_card _
      refine two_dvd_of_dvd_two_pow_of_ne_one hdvd fun h1 ↦ ?_
      obtain ⟨s, hs⟩ := hnofix ω.out
      have hsub : Subsingleton (_root_.MulAction.orbit N ω.out) :=
        Fintype.card_le_one_iff_subsingleton.mp h1.le
      have heq := congrArg Subtype.val (Subsingleton.elim
        (⟨s • ω.out, _root_.MulAction.mem_orbit ω.out s⟩ : _root_.MulAction.orbit N ω.out)
        (⟨ω.out, _root_.MulAction.mem_orbit_self ω.out⟩ : _root_.MulAction.orbit N ω.out))
      exact hs heq
    have hsum : Fintype.card (ZMod n) =
        ∑ ω : _root_.MulAction.orbitRel.Quotient N (ZMod n),
          Fintype.card (_root_.MulAction.orbit N ω.out) := by
      rw [← Fintype.card_sigma]
      exact Fintype.card_congr (_root_.MulAction.selfEquivSigmaOrbits N (ZMod n))
    have h2n : 2 ∣ n := by
      rw [← _root_.ZMod.card n, hsum]
      exact Finset.dvd_sum fun ω _ ↦ h2_orb ω
    exact (Nat.not_odd_iff_even.mpr (even_iff_two_dvd.mpr h2n)) hS.odd
  obtain ⟨i₀, hi₀⟩ := hex_fix
  -- `G` acts transitively on factor indices via `2`-transitivity on `(none, some i)`.
  have hG_trans : ∀ j : ZMod n, ∃ g : G, ψ g i₀ = j := by
    intro j
    obtain ⟨g, hg0, hgi⟩ := _root_.MulAction.is_two_pretransitive_iff.mp h2
      (Option.some_ne_none i₀).symm (Option.some_ne_none j).symm
    refine ⟨g, ?_⟩
    have hadj : ((hS.factor i₀).map g.1.toEmbedding).Adj (g.1 none) (g.1 (some i₀)) :=
      (_root_.SimpleGraph.map_adj_apply (f := g.1.toEmbedding) (G := hS.factor i₀)).mpr
        ((hS.factor_adj_none_some i₀ i₀).mpr rfl)
    rw [hψ_map, show g.1 none = none from hg0, show g.1 (some i₀) = some j from hgi,
      hS.factor_adj_none_some] at hadj
    exact hadj.symm
  -- Since `N ◁ G`, every `s ∈ N` fixes EVERY factor `hS.factor j`.
  have hN_fix_all : ∀ (s : N) (j : ZMod n), ψ s.1 j = j := by
    intro s j
    obtain ⟨g, rfl⟩ := hG_trans j
    have hconj_mem : g⁻¹ * s.1 * g ∈ N := by
      have hnorm : N.Normal := inferInstance
      simpa [mul_assoc] using hnorm.conj_mem' s.1 s.2 g
    have hfix := hi₀ ⟨g⁻¹ * s.1 * g, hconj_mem⟩
    have h1 : (ψ g)⁻¹ (ψ s.1 (ψ g i₀)) = i₀ := by
      simpa [map_mul, map_inv, Equiv.Perm.mul_apply] using hfix
    simpa using congrArg (ψ g) h1
  have hfactor_adj_iff : ∀ (j : ZMod n) (u v : Option (ZMod n)),
      (hS.factor j).Adj u v ↔ hS.factorPartner j u = v := by
    intro j u v
    cases u with
    | none =>
      cases v with
      | none => simp [hS.factorPartner_none]
      | some y => simp [hS.factor_adj_none_some, hS.factorPartner_none, eq_comm]
    | some x =>
      by_cases hxj : x = j
      · subst hxj
        cases v with
        | none => simp [hS.factor_adj_some_none, hS.factorPartner_some_self]
        | some y =>
          simp only [hS.factor_adj_some_some, hS.factorPartner_some_self, reduceCtorEq, iff_false]
          intro hmem
          exact hS.zero_notMem hmem (by simp)
      · rw [hS.factorPartner_some_of_ne hxj]
        cases v with
        | none => simp [hS.factor_adj_some_none, hxj]
        | some y =>
          simp only [hS.factor_adj_some_some, Option.some.injEq]
          rw [← hS.partner_eq_iff (sub_ne_zero.mpr hxj)]
          exact eq_sub_iff_add_eq
  have hfactor_eq_toSimpleGraph : ∀ j : ZMod n,
      hS.factor j = (hS.isOneFactor_factorPartner j).toSimpleGraph := by
    intro j
    ext u v
    exact hfactor_adj_iff j u v
  -- Consequently every `s ∈ N` commutes with every `hS.factorPartner j`.
  have hN_comm_partner : ∀ (s : N) (j : ZMod n) (v : Option (ZMod n)),
      hS.factorPartner j (s.1.1 v) = s.1.1 (hS.factorPartner j v) := by
    intro s j v
    have hadj : (hS.factor j).Adj v (hS.factorPartner j v) := (hfactor_adj_iff j v _).mpr rfl
    have hadj' : ((hS.factor j).map s.1.1.toEmbedding).Adj (s.1.1 v)
        (s.1.1 (hS.factorPartner j v)) :=
      (_root_.SimpleGraph.map_adj_apply (f := s.1.1.toEmbedding) (G := hS.factor j)).mpr hadj
    rw [hψ_map s.1 j, hN_fix_all s j] at hadj'
    exact (hfactor_adj_iff j (s.1.1 v) _).mp hadj'
  -- Pick `s₀, s₁ ∈ N` sending `none` to `factorPartner 0 none` and `factorPartner 1 none`.
  obtain ⟨s₀, hs₀⟩ := htrans.exists_smul_eq none (hS.factorPartner 0 none)
  obtain ⟨s₁, hs₁⟩ := htrans.exists_smul_eq none (hS.factorPartner 1 none)
  have hcomm01 : s₀ * s₁ = s₁ * s₀ := hcomm.is_comm.comm s₀ s₁
  have hswap : hS.factorPartner 1 (hS.factorPartner 0 none) =
      hS.factorPartner 0 (hS.factorPartner 1 none) := by
    have h1 : s₀.1.1 (s₁.1.1 none) = s₁.1.1 (s₀.1.1 none) := by
      have := congrArg (fun t : N ↦ t.1.1 none) hcomm01
      simpa [Subgroup.coe_mul, Equiv.Perm.mul_apply] using this
    change s₀.1.1 none = hS.factorPartner 0 none at hs₀
    change s₁.1.1 none = hS.factorPartner 1 none at hs₁
    rw [hs₁, hs₀, ← hN_comm_partner s₀ 1 none, ← hN_comm_partner s₁ 0 none, hs₀, hs₁] at h1
    exact h1
  have hiter2 : (hS.factorPartner 1 ∘ hS.factorPartner 0)^[2] none = none := by
    change hS.factorPartner 1 (hS.factorPartner 0
      (hS.factorPartner 1 (hS.factorPartner 0 none))) = none
    rw [hswap, (hS.isOneFactor_factorPartner 0).apply_apply,
      (hS.isOneFactor_factorPartner 1).apply_apply]
  have h01 : (0 : ZMod n) ≠ 1 := by
    have : Nontrivial (ZMod n) := _root_.ZMod.nontrivial_iff.mpr (by omega)
    exact zero_ne_one
  obtain ⟨m, hm_eq⟩ := hS.odd
  have hcard2 : Fintype.card (Option (ZMod n)) = 2 * (m + 1) := by
    rw [Fintype.card_option, _root_.ZMod.card]; omega
  have hham : ((hS.isOneFactor_factorPartner 0).toSimpleGraph ⊔
      (hS.isOneFactor_factorPartner 1).toSimpleGraph).IsHamiltonian := by
    rw [← hfactor_eq_toSimpleGraph 0, ← hfactor_eq_toSimpleGraph 1]
    exact hperf.isHamiltonian_sup h01
  have hne := (PaperLib.SimpleGraph.IsOneFactor.isHamiltonian_sup_iff_iterate_ne
    (hS.isOneFactor_factorPartner 0) (hS.isOneFactor_factorPartner 1) hcard2
    (by omega : 2 ≤ m + 1) none).mp hham 2 (by omega) (by omega)
  exact hne hiter2

end PaperLib.ZMod

/-! ### standard Lean axioms Order Lower Bounds for Higher Projective and Symplectic Socles -/

namespace PaperLib.Matrix

open _root_.Matrix

private lemma psl_three_factor_bound {d Q m : ℕ} (hd : 3 ≤ d) (hQ3 : 3 ≤ Q)
    (hm_mul : m * (Q - 1) = Q ^ d - 1) :
    m * (m - 1) * (m - 2) * (Q - 1) ^ 2 < (Q ^ d - 1) * (Q ^ d - Q) * (Q ^ d - Q ^ 2) := by
  have hQ3_le : Q ^ 3 ≤ Q ^ d := Nat.pow_le_pow_right (by omega) hd
  have hm_ge : Q ^ 2 + Q + 1 ≤ m := by
    have h1 : (Q ^ 2 + Q + 1) * (Q - 1) ≤ m * (Q - 1) := by
      rw [hm_mul]
      have hcube : (Q ^ 2 + Q + 1) * (Q - 1) = Q ^ 3 - 1 := by
        zify [show 1 ≤ Q by omega, show 1 ≤ Q ^ 3 by exact Nat.one_le_pow 3 Q (by omega)]
        ring
      omega
    exact Nat.le_of_mul_le_mul_right h1 (by omega)
  have hQd1 : 1 ≤ Q ^ d := Nat.one_le_pow d Q (by omega)
  have hQ1 : 1 ≤ Q := by omega
  have hm1 : 1 ≤ m := by nlinarith
  have hm2 : 2 ≤ m := by nlinarith
  have hmQ1 : Q + 1 ≤ m := by nlinarith
  have hQdQ : Q ≤ Q ^ d := le_trans (by nlinarith : Q ≤ Q ^ 3) hQ3_le
  have hQdQ2 : Q ^ 2 ≤ Q ^ d := le_trans (by nlinarith : Q ^ 2 ≤ Q ^ 3) hQ3_le
  have hf1 : Q ^ d - 1 = m * (Q - 1) := hm_mul.symm
  have hf2 : Q ^ d - Q = (m - 1) * (Q - 1) := by
    zify [hm1, hQdQ, hQ1, hQd1] at hm_mul ⊢
    linarith
  have hf3 : Q ^ d - Q ^ 2 = (m - (Q + 1)) * (Q - 1) := by
    zify [hmQ1, hQdQ2, hQ1, hQd1] at hm_mul ⊢
    linear_combination -hm_mul
  rw [hf1, hf2, hf3]
  have hcore : m - 2 < (m - (Q + 1)) * (Q - 1) := by
    zify [hmQ1, hm2, hQ1]
    have hgeZ : (Q : ℤ) ^ 2 + (Q : ℤ) + 1 ≤ (m : ℤ) := by exact_mod_cast hm_ge
    have hQ3Z : (3 : ℤ) ≤ (Q : ℤ) := by exact_mod_cast hQ3
    nlinarith
  have hpos : 0 < m * (m - 1) * (Q - 1) ^ 2 := by
    have h1 : 0 < m := by omega
    have h2 : 0 < m - 1 := by omega
    have h3 : 0 < (Q - 1) ^ 2 := Nat.pow_pos (by omega)
    exact Nat.mul_pos (Nat.mul_pos h1 h2) h3
  calc
    m * (m - 1) * (m - 2) * (Q - 1) ^ 2 =
        m * (m - 1) * (Q - 1) ^ 2 * (m - 2) := by ring
    _ < m * (m - 1) * (Q - 1) ^ 2 * ((m - (Q + 1)) * (Q - 1)) :=
        Nat.mul_lt_mul_of_pos_left hcore hpos
    _ = m * (Q - 1) * ((m - 1) * (Q - 1)) * ((m - (Q + 1)) * (Q - 1)) := by ring

/-- For `3 ≤ d` and `q : TauCeti.PrimePower` such that `m := (q.card ^ d - 1) / (q.card - 1)` is
even, we have `m * (m - 1) * (m - 2) < Nat.card (PSL(d, GaloisField q.p q.exponent))`. -/
theorem mul_sub_one_mul_sub_two_lt_natCard_psl {d : ℕ} {q : TauCeti.PrimePower}
    [Fact q.p.Prime] (hd : 3 ≤ d) (heven : Even ((q.card ^ d - 1) / (q.card - 1))) :
    let m := (q.card ^ d - 1) / (q.card - 1)
    m * (m - 1) * (m - 2) <
      Nat.card (ProjectiveSpecialLinearGroup (Fin d) (GaloisField q.p q.exponent)) := by
  let F := GaloisField q.p q.exponent
  have : Fintype F := Fintype.ofFinite F
  set Q := q.card
  set m := (Q ^ d - 1) / (Q - 1)
  have hQ2 : 2 ≤ Q := q.isPrimePow_card.two_le
  have hQ3 : 3 ≤ Q := by
    by_contra hlt
    have hQeq : Q = 2 := by omega
    have hm_eq : m = 2 ^ d - 1 := by simp [m, hQeq]
    have h2dvd : 2 ∣ 2 ^ d := dvd_pow_self 2 (by omega)
    obtain ⟨r, hr⟩ := h2dvd
    have hpos : 1 ≤ 2 ^ d := Nat.one_le_pow d 2 (by decide)
    have hodd : Odd m := ⟨r - 1, by omega⟩
    exact (Nat.not_odd_iff_even.mpr heven) hodd
  have hcardF_nat : Nat.card F = Q := by
    simpa [F, Q, TauCeti.PrimePower.card_def] using
      GaloisField.card q.p q.exponent q.exponent_pos.ne'
  have hcardF : Fintype.card F = Q := by
    rw [← Nat.card_eq_fintype_card, hcardF_nat]
  have hcardF_units : Nat.card Fˣ = Q - 1 := by
    rw [Nat.card_units, hcardF_nat]
  have : NeZero d := ⟨by omega⟩
  have hSL_mul : Nat.card (SpecialLinearGroup (Fin d) F) * (Q - 1) =
      ∏ i : Fin d, (Q ^ d - Q ^ (i : ℕ)) := by
    rw [← hcardF_units, card_SL_mul_card_units, card_GL_field, hcardF]
  have hcenter_le : Nat.card (Subgroup.center (SpecialLinearGroup (Fin d) F)) ≤ Q - 1 := by
    have heq := Nat.card_congr
      (SpecialLinearGroup.center_equiv_rootsOfUnity' (R := F) (⟨0, by omega⟩ : Fin d)).toEquiv
    rw [heq, ← hcardF_units]
    exact Subgroup.card_le_card_group _
  have hSL_eq : Nat.card (SpecialLinearGroup (Fin d) F) =
      Nat.card (ProjectiveSpecialLinearGroup (Fin d) F) *
        Nat.card (Subgroup.center (SpecialLinearGroup (Fin d) F)) := by
    simpa [ProjectiveSpecialLinearGroup, mul_comm] using
      Subgroup.card_eq_card_quotient_mul_card_subgroup
        (Subgroup.center (SpecialLinearGroup (Fin d) F))
  have hPSL_upper : ∏ i : Fin d, (Q ^ d - Q ^ (i : ℕ)) ≤
      Nat.card (ProjectiveSpecialLinearGroup (Fin d) F) * (Q - 1) ^ 2 := by
    calc
      ∏ i : Fin d, (Q ^ d - Q ^ (i : ℕ)) =
          Nat.card (SpecialLinearGroup (Fin d) F) * (Q - 1) := hSL_mul.symm
      _ = Nat.card (ProjectiveSpecialLinearGroup (Fin d) F) *
            Nat.card (Subgroup.center (SpecialLinearGroup (Fin d) F)) * (Q - 1) := by
          rw [hSL_eq]
      _ ≤ Nat.card (ProjectiveSpecialLinearGroup (Fin d) F) * (Q - 1) * (Q - 1) := by
          gcongr
      _ = Nat.card (ProjectiveSpecialLinearGroup (Fin d) F) * (Q - 1) ^ 2 := by ring
  let i0 : Fin d := ⟨0, by omega⟩
  let i1 : Fin d := ⟨1, by omega⟩
  let i2 : Fin d := ⟨2, by omega⟩
  let S : Finset (Fin d) := {i0, i1, i2}
  have hprod_ge : (Q ^ d - 1) * (Q ^ d - Q) * (Q ^ d - Q ^ 2) ≤
      ∏ i : Fin d, (Q ^ d - Q ^ (i : ℕ)) := by
    have hsub : ∏ i ∈ S, (Q ^ d - Q ^ (i : ℕ)) ≤ ∏ i : Fin d, (Q ^ d - Q ^ (i : ℕ)) :=
      Finset.prod_le_prod_of_subset_of_one_le (Finset.subset_univ S) fun i _ _ ↦ by
        have hlt : Q ^ (i : ℕ) < Q ^ d := Nat.pow_lt_pow_right (by omega) i.2
        omega
    have hS_prod : ∏ i ∈ S, (Q ^ d - Q ^ (i : ℕ)) =
        (Q ^ d - 1) * (Q ^ d - Q) * (Q ^ d - Q ^ 2) := by
      have h0_nmem : i0 ∉ ({i1, i2} : Finset (Fin d)) := by
        simp [i0, i1, i2, Fin.ext_iff]
      have h1_nmem : i1 ∉ ({i2} : Finset (Fin d)) := by
        simp [i1, i2, Fin.ext_iff]
      simp only [S, Finset.prod_insert h0_nmem, Finset.prod_insert h1_nmem,
        Finset.prod_singleton, i0, i1, i2, pow_zero, pow_one]
      ring
    rwa [← hS_prod]
  have hm_mul : m * (Q - 1) = Q ^ d - 1 :=
    Nat.div_mul_cancel (by simpa using Nat.sub_dvd_pow_sub_pow Q 1 d)
  have hlt_prod := psl_three_factor_bound hd hQ3 hm_mul
  have hlt_sq : m * (m - 1) * (m - 2) * (Q - 1) ^ 2 <
      Nat.card (ProjectiveSpecialLinearGroup (Fin d) F) * (Q - 1) ^ 2 :=
    lt_of_lt_of_le (lt_of_lt_of_le hlt_prod hprod_ge) hPSL_upper
  exact Nat.lt_of_mul_lt_mul_right hlt_sq

private lemma card_upperTriangular_fin (k : ℕ) :
    Fintype.card {p : Fin k × Fin k // p.1 ≤ p.2} = k * (k + 1) / 2 := by
  let A : Finset (Fin k × Fin k) := Finset.univ.filter fun p ↦ p.1 ≤ p.2
  let B : Finset (Fin k × Fin k) := Finset.univ.filter fun p ↦ p.2 ≤ p.1
  let D : Finset (Fin k × Fin k) := Finset.univ.filter fun p ↦ p.1 = p.2
  have hunion : A ∪ B = Finset.univ := by
    ext p
    simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact le_total p.1 p.2
  have hinter : A ∩ B = D := by
    ext p
    simp only [A, B, D, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and]
    exact le_antisymm_iff.symm
  have hB_eq : B = A.image Prod.swap := by
    ext ⟨i, j⟩
    simp only [B, A, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Prod.exists,
      Prod.swap_prod_mk, Prod.mk.injEq]
    exact ⟨fun h ↦ ⟨j, i, h, rfl, rfl⟩, fun ⟨a, b, hab, h1, h2⟩ ↦ by subst h1 h2; exact hab⟩
  have hB_card : B.card = A.card := by
    rw [hB_eq, Finset.card_image_of_injective _ Prod.swap_injective]
  have hD_eq : D = Finset.univ.image fun i : Fin k ↦ (i, i) := by
    ext ⟨i, j⟩
    simp only [D, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Prod.mk.injEq]
    exact ⟨fun h ↦ ⟨i, rfl, h⟩, fun ⟨a, h1, h2⟩ ↦ h1.symm.trans h2⟩
  have hD_card : D.card = k := by
    rw [hD_eq, Finset.card_image_of_injective _ fun _ _ h ↦ (Prod.mk.inj h).1, Finset.card_univ,
      Fintype.card_fin]
  have hsum := Finset.card_union_add_card_inter A B
  rw [hunion, hinter, hB_card, hD_card, Finset.card_univ, Fintype.card_prod,
    Fintype.card_fin] at hsum
  have hA_card : A.card = k * (k + 1) / 2 := by
    have : 2 * A.card = k * (k + 1) := by linarith [show k * (k + 1) = k * k + k by ring]
    omega
  rw [Fintype.card_subtype]
  exact hA_card

private lemma two_pow_le_natCard_symplecticGroup (k : ℕ) :
    2 ^ (k * (k - 1) + k * (k + 1) / 2) ≤ Nat.card (symplecticGroup (Fin k) (ZMod 2)) := by
  let U := {p : Fin k × Fin k // p.1 ≤ p.2}
  let symOf : (U → ZMod 2) → _root_.Matrix (Fin k) (Fin k) (ZMod 2) := fun f ↦
    _root_.Matrix.of fun i j ↦ if h : i ≤ j then f ⟨(i, j), h⟩ else f ⟨(j, i), le_of_not_ge h⟩
  have hsymOf_symm : ∀ f : U → ZMod 2, (symOf f)ᵀ = symOf f := fun f ↦ by
    ext i j
    simp only [transpose_apply, symOf, of_apply]
    by_cases h1 : j ≤ i <;> by_cases h2 : i ≤ j
    · have hij : i = j := le_antisymm h2 h1
      subst hij; simp
    · simp [h1, h2]
    · simp [h1, h2]
    · exact absurd (le_total j i) (by simp [h1, h2])
  let Φ : GL (Fin k) (ZMod 2) × (U → ZMod 2) → symplecticGroup (Fin k) (ZMod 2) :=
    fun p ↦ ⟨fromBlocks p.1.1 (p.1.1 * symOf p.2) 0 (p.1⁻¹).1ᵀ, by
      rw [SymplecticGroup.fromBlocks_mem_iff]
      have hinv : (p.1⁻¹).1 * p.1.1 = 1 := by simp
      refine ⟨by simp, ?_, ?_⟩
      · rw [transpose_mul, hsymOf_symm, _root_.Matrix.mul_assoc, ← transpose_mul, hinv,
          transpose_one, _root_.Matrix.mul_one, transpose_transpose, ← _root_.Matrix.mul_assoc,
          hinv, _root_.Matrix.one_mul]
      · rw [transpose_zero, _root_.Matrix.zero_mul, sub_zero, ← transpose_mul, hinv,
          transpose_one]⟩
  have hΦ_inj : Function.Injective Φ := by
    rintro ⟨A₁, f₁⟩ ⟨A₂, f₂⟩ h
    have hval := fromBlocks_inj.mp (congrArg Subtype.val h)
    have hA : A₁ = A₂ := Units.ext hval.1
    subst hA
    have hS : symOf f₁ = symOf f₂ := by
      have h1 := congrArg (fun M ↦ (A₁⁻¹).1 * M) hval.2.1
      have hinv : (A₁⁻¹).1 * A₁.1 = 1 := by simp
      simpa [← _root_.Matrix.mul_assoc, hinv] using h1
    refine Prod.ext rfl (funext fun ⟨⟨i, j⟩, hij⟩ ↦ ?_)
    have hij' := congrFun (congrFun hS i) j
    simpa [symOf, hij] using hij'
  have hle_prod : Nat.card (GL (Fin k) (ZMod 2)) * Nat.card (U → ZMod 2) ≤
      Nat.card (symplecticGroup (Fin k) (ZMod 2)) := by
    rw [← Nat.card_prod]
    exact Nat.card_le_card_of_injective Φ hΦ_inj
  have hGL_ge : 2 ^ (k * (k - 1)) ≤ Nat.card (GL (Fin k) (ZMod 2)) := by
    rw [card_GL_field, _root_.ZMod.card]
    calc
      2 ^ (k * (k - 1)) = ∏ _i : Fin k, 2 ^ (k - 1) := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, mul_comm]
      _ ≤ ∏ i : Fin k, (2 ^ k - 2 ^ (i : ℕ)) :=
        Finset.prod_le_prod fun i _ ↦ by
          have hk1 : 1 ≤ k := by have := i.2; omega
          have h1 : 2 ^ (i : ℕ) ≤ 2 ^ (k - 1) := Nat.pow_le_pow_right (by decide) (by omega)
          have h2 : 2 ^ k = 2 * 2 ^ (k - 1) := by
            conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
          omega
  have hU_card : Nat.card (U → ZMod 2) = 2 ^ (k * (k + 1) / 2) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_fun, _root_.ZMod.card, card_upperTriangular_fin]
  calc
    2 ^ (k * (k - 1) + k * (k + 1) / 2) = 2 ^ (k * (k - 1)) * 2 ^ (k * (k + 1) / 2) := pow_add ..
    _ ≤ Nat.card (GL (Fin k) (ZMod 2)) * Nat.card (U → ZMod 2) := by
      rw [hU_card]; exact Nat.mul_le_mul_right _ hGL_ge
    _ ≤ Nat.card (symplecticGroup (Fin k) (ZMod 2)) := hle_prod

/-- For `4 ≤ k` and `m = 2 ^ (k - 1) * (2 ^ k ± 1)`, we have
`m * (m - 1) * (m - 2) < Nat.card (Matrix.symplecticGroup (Fin k) (ZMod 2))`. -/
theorem mul_sub_one_mul_sub_two_lt_natCard_symplecticGroup {k m : ℕ} (hk : 4 ≤ k)
    (hm : m = 2 ^ (k - 1) * (2 ^ k + 1) ∨ m = 2 ^ (k - 1) * (2 ^ k - 1)) :
    m * (m - 1) * (m - 2) < Nat.card (symplecticGroup (Fin k) (ZMod 2)) := by
  refine lt_of_lt_of_le ?_ (two_pow_le_natCard_symplecticGroup k)
  rcases eq_or_lt_of_le hk with rfl | hk5
  · rcases hm with rfl | rfl <;> decide
  · have hm_lt : m < 2 ^ (2 * k) := by
      have hm_le : m ≤ 2 ^ (k - 1) * (2 ^ k + 1) := by
        rcases hm with rfl | rfl
        · exact le_rfl
        · exact Nat.mul_le_mul_left _ ((Nat.sub_le (2 ^ k) 1).trans (Nat.le_add_right _ 1))
      have hlt : 2 ^ (k - 1) < 2 ^ (2 * k - 1) :=
        Nat.pow_lt_pow_right (by decide) (by omega)
      have h1 : 2 ^ (k - 1) * 2 ^ k = 2 ^ (2 * k - 1) := by
        rw [← pow_add, show k - 1 + k = 2 * k - 1 by omega]
      have h2 : 2 ^ (2 * k) = 2 ^ (2 * k - 1) + 2 ^ (2 * k - 1) := by
        conv_lhs => rw [show 2 * k = (2 * k - 1) + 1 by omega, pow_succ, mul_two]
      calc
        m ≤ 2 ^ (k - 1) * (2 ^ k + 1) := hm_le
        _ = 2 ^ (2 * k - 1) + 2 ^ (k - 1) := by rw [mul_add, mul_one, h1]
        _ < 2 ^ (2 * k - 1) + 2 ^ (2 * k - 1) := by omega
        _ = 2 ^ (2 * k) := h2.symm
    have hcube : m * (m - 1) * (m - 2) < (2 ^ (2 * k)) ^ 3 := by
      have hle : m * (m - 1) * (m - 2) ≤ m ^ 3 := by
        calc
          m * (m - 1) * (m - 2) ≤ m * m * m := by gcongr <;> omega
          _ = m ^ 3 := by ring
      exact lt_of_le_of_lt hle (Nat.pow_lt_pow_left hm_lt (by decide))
    have hexp : 6 * k ≤ k * (k - 1) + k * (k + 1) / 2 := by
      have h2 : 12 * k ≤ 2 * (k * (k - 1)) + k * (k + 1) := by
        zify [show 1 ≤ k by omega]
        nlinarith
      have hev : 2 ∣ k * (k + 1) := by
        rcases Nat.even_or_odd k with ⟨r, hr⟩ | ⟨r, hr⟩
        · exact ⟨r * (k + 1), by rw [hr]; ring⟩
        · exact ⟨k * (r + 1), by rw [hr]; ring⟩
      omega
    calc
      m * (m - 1) * (m - 2) < (2 ^ (2 * k)) ^ 3 := hcube
      _ = 2 ^ (6 * k) := by rw [← pow_mul, show 2 * k * 3 = 6 * k by ring]
      _ ≤ 2 ^ (k * (k - 1) + k * (k + 1) / 2) := Nat.pow_le_pow_right (by decide) hexp

end PaperLib.Matrix

/-! ### Exclusion of 2-Transitive Automorphism Groups (`@[megatheorem_corollary]`) -/

namespace PaperLib.ZMod

open _root_.ZMod

private lemma isMultiplierInvariant_zpowers {n : ℕ} {a : (ZMod n)ˣ}
    {S : Finset (Sym2 (ZMod n))} (ha : scalePairFinset a S = S) :
    IsMultiplierInvariant (Subgroup.zpowers a) S := by
  have hainv : scalePairFinset a⁻¹ S = S := by
    have h := congrArg (scalePairFinset a⁻¹) ha
    simpa [← scalePairFinset_mul] using h.symm
  have hpow : ∀ (u : (ZMod n)ˣ), scalePairFinset u S = S →
      ∀ k : ℕ, scalePairFinset (u ^ k) S = S := by
    intro u hu k
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', scalePairFinset_mul, ih, hu]
  rw [isMultiplierInvariant_iff]
  rintro u ⟨k, rfl⟩
  cases k with
  | ofNat k => exact hpow a ha k
  | negSucc k => simpa [zpow_negSucc, ← inv_pow] using hpow a⁻¹ hainv (k + 1)

private lemma two_mul_triple_lt_factorial' {m : ℕ} (hm : 6 ≤ m) :
    2 * (m * (m - 1) * (m - 2)) < Nat.factorial m := by
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    rw [Nat.factorial_succ, show k + 1 - 1 = k by omega, show k + 1 - 2 = k - 1 by omega]
    have hstep : 2 * ((k + 1) * k * (k - 1)) ≤ (k + 1) * (2 * (k * (k - 1) * (k - 2))) := by
      have h1 : 2 * ((k + 1) * k * (k - 1)) * 1 ≤
          2 * ((k + 1) * k * (k - 1)) * (k - 2) := Nat.mul_le_mul_left _ (by omega)
      nlinarith
    have hlt : (k + 1) * (2 * (k * (k - 1) * (k - 2))) < (k + 1) * Nat.factorial k :=
      Nat.mul_lt_mul_of_pos_left ih (by omega)
    omega

private lemma false_of_admissible_pair_of_two_primes {n p q : ℕ} {a b : (ZMod n)ˣ}
    (hp : p.Prime) (hq : q.Prime) (hpn : p ∣ n) (hqn : q ∣ n)
    (hgcd : Nat.gcd (p - 1) (q - 1) = 2)
    (hUa : IsAdmissibleMultiplier (Subgroup.zpowers a))
    (hUb : IsAdmissibleMultiplier (Subgroup.zpowers b)) (hab_ne : a * b ≠ 1) : False := by
  have heq_bot : ∀ {U : Subgroup (ZMod n)ˣ}, IsAdmissibleMultiplier U → U = ⊥ := fun hU ↦
    hU.eq_bot_of_forall_odd_dvd_eq_one fun d hodd hd ↦ by
      have hd2 : d ∣ 2 := hgcd ▸ Nat.dvd_gcd (hd p hp hpn) (hd q hq hqn)
      rcases (Nat.dvd_prime Nat.prime_two).mp hd2 with rfl | rfl
      · rfl
      · exact absurd hodd (by decide)
  have ha1 : a = 1 := Subgroup.mem_bot.mp (heq_bot hUa ▸ Subgroup.mem_zpowers a)
  have hb1 : b = 1 := Subgroup.mem_bot.mp (heq_bot hUb ▸ Subgroup.mem_zpowers b)
  exact hab_ne (by simp [ha1, hb1])

/-- **Unconditional exclusion of $2$-transitive automorphism groups**: for any positive `n` (without
any external degree restriction such as `n ≠ 27`), if `S_a, S_b` are starters in `ZMod n` inducing
perfect `1`-factorizations with `a S_a = S_a`, `b S_b = S_b`, `a * b ≠ 1`, and
`¬ IsUnit (((a * b : (ZMod n)ˣ) : ZMod n) - 1)`, then
`PaperLib.SimpleGraph.factorizationAutGroup hSa.factor` does not act $2$-pretransitively on
`Option (ZMod n)`. -/
@[megatheorem_corollary]
theorem IsStarter.not_isTwoPretransitive_autGroup_of_perfect {n : ℕ} [NeZero n]
    {a b : (ZMod n)ˣ} {Sa Sb : Finset (Sym2 (ZMod n))}
    (hSa : IsStarter Sa) (hSb : IsStarter Sb)
    (hpa : PaperLib.SimpleGraph.IsPerfectOneFactorization
      (⊤ : SimpleGraph (Option (ZMod n))) hSa.factor)
    (hpb : PaperLib.SimpleGraph.IsPerfectOneFactorization
      (⊤ : SimpleGraph (Option (ZMod n))) hSb.factor)
    (ha : PaperLib.ZMod.scalePairFinset a Sa = Sa)
    (hb : PaperLib.ZMod.scalePairFinset b Sb = Sb)
    (hab_ne : a * b ≠ 1) (hab_nu : ¬ IsUnit (((a * b : (ZMod n)ˣ) : ZMod n) - 1)) :
    ¬ _root_.MulAction.IsMultiplyPretransitive
        (PaperLib.SimpleGraph.factorizationAutGroup hSa.factor) (Option (ZMod n)) 2 := by
  intro h2
  have hodd : Odd n := hSa.odd
  have hn1 : n ≠ 1 := by
    rintro rfl
    exact hab_ne (Subsingleton.elim _ _)
  have hn3 : 3 ≤ n := by
    obtain ⟨r, hr⟩ := hodd; omega
  have hnot_prime : ¬ n.Prime := by
    intro hnp
    have : Fact n.Prime := ⟨hnp⟩
    have hne : ((a * b : (ZMod n)ˣ) : ZMod n) - 1 ≠ 0 :=
      sub_ne_zero.mpr fun h ↦ hab_ne (Units.ext h)
    exact hab_nu (isUnit_iff_ne_zero.mpr hne)
  have hUa : IsAdmissibleMultiplier (Subgroup.zpowers a) :=
    hSa.isAdmissibleMultiplier_of_perfect hn3 hnot_prime (isMultiplierInvariant_zpowers ha) hpa
  have hUb : IsAdmissibleMultiplier (Subgroup.zpowers b) :=
    hSb.isAdmissibleMultiplier_of_perfect hn3 hnot_prime (isMultiplierInvariant_zpowers hb) hpb
  have hnot_pp : ¬ IsPrimePow n :=
    not_isPrimePow_of_admissible_mul_sub_one_not_isUnit hUa hUb hab_ne hab_nu
  have hn15 : 15 ≤ n := by
    by_contra hlt
    have hn_lt : n < 15 := by omega
    interval_cases n
    · exact hnot_pp (by decide : Nat.Prime 3).isPrimePow
    · exact absurd hodd (by decide)
    · exact hnot_pp (by decide : Nat.Prime 5).isPrimePow
    · exact absurd hodd (by decide)
    · exact hnot_pp (by decide : Nat.Prime 7).isPrimePow
    · exact absurd hodd (by decide)
    · exact hnot_pp ⟨3, 2, Nat.prime_three.prime, by decide, by decide⟩
    · exact absurd hodd (by decide)
    · exact hnot_pp (by decide : Nat.Prime 11).isPrimePow
    · exact absurd hodd (by decide)
    · exact hnot_pp (by decide : Nat.Prime 13).isPrimePow
    · exact absurd hodd (by decide)
  set G := PaperLib.SimpleGraph.factorizationAutGroup hSa.factor
  have hcardV : Fintype.card (Option (ZMod n)) = n + 1 := by
    rw [Fintype.card_option, _root_.ZMod.card]
  have hcardN : Nat.card (Option (ZMod n)) = n + 1 := by
    rw [Nat.card_eq_fintype_card, hcardV]
  rcases PaperLib.MulAction.cameronPraeger_doublyTransitive (G := G) (Ω := Option (ZMod n))
      (by omega) h2 with haff | has
  · exact hSa.not_isAffineTwoTransitive_autGroup_of_perfect (by omega) hpa haff
  · have hconn : ∀ ⦃i j k : ZMod n⦄, i ≠ j → i ≠ k → j ≠ k →
        (hSa.factor i ⊔ hSa.factor j ⊔ hSa.factor k).Connected :=
      fun _ _ _ hij _ _ ↦ (hpa.isHamiltonian_sup hij).connected.mono le_sup_left
    have hsoc_le : Nat.card (Subgroup.socle G) ≤ (n + 1) * n * (n - 1) := by
      have h1 := Subgroup.card_le_card_group (Subgroup.socle G)
      have h2' := PaperLib.MulAction.card_le_mul_sub_one_mul_sub_two_of_fixedPoints_le_two
        (V := Option (ZMod n)) (G := G) (by omega)
        fun g hg hg1 u v w huv huw hvw hu hv hw ↦
          hg1 (PaperLib.SimpleGraph.eq_one_of_three_fixed_points_of_sup_three_connected
            hSa.isKFactorization hconn hg huv huw hvw hu hv hw)
      rw [hcardV] at h2'
      simpa [Nat.add_sub_cancel] using h1.trans h2'
    have hpair := has.2.2.2.2.1
    rw [hcardN] at hpair
    rcases hpair with ⟨_, ⟨eAlt⟩⟩ | ⟨h15, _⟩ | ⟨d, q, hd, _, hcard, ⟨ePSL⟩⟩ |
      ⟨h11, _⟩ | ⟨h28, _⟩ | ⟨k, hk, hkeq, ⟨eSp⟩⟩ | ⟨q, _, hcard, _⟩ |
      ⟨k, _, hcard, _⟩ | ⟨k, _, hcard, _⟩ | ⟨_, hs, _⟩
    · have : Nontrivial (Fin (n + 1)) :=
        Fintype.one_lt_card_iff_nontrivial.mp (by rw [Fintype.card_fin]; omega)
      have halt : 2 * Nat.card (alternatingGroup (Fin (n + 1))) = Nat.factorial (n + 1) := by
        rw [two_mul_nat_card_alternatingGroup, Nat.card_perm, Nat.card_eq_fintype_card,
          Fintype.card_fin]
      have hsoc_eq : Nat.card (Subgroup.socle G) =
          Nat.card (alternatingGroup (Fin (n + 1))) := Nat.card_congr eAlt.toEquiv
      have hlt := two_mul_triple_lt_factorial' (m := n + 1) (by omega)
      simp only [Nat.add_sub_cancel, show n + 1 - 2 = n - 1 by omega] at hlt
      omega
    · omega
    · rcases eq_or_lt_of_le hd with rfl | hd3
      · have hq2 : 2 ≤ q.card := q.isPrimePow_card.two_le
        have hdiv : (q.card ^ 2 - 1) / (q.card - 1) = q.card + 1 := by
          have hsq : q.card ^ 2 - 1 = (q.card + 1) * (q.card - 1) := by
            simpa only [one_pow] using Nat.sq_sub_sq q.card 1
          rw [hsq, Nat.mul_div_cancel _ (by omega)]
        rw [hdiv] at hcard
        have hn_eq : n = q.card := by omega
        exact hnot_pp (hn_eq ▸ q.isPrimePow_card)
      · have : Fact q.p.Prime := ⟨q.prime_p⟩
        have hev : Even ((q.card ^ d - 1) / (q.card - 1)) := by
          rw [← hcard]; exact hodd.add_one
        have hlt := PaperLib.Matrix.mul_sub_one_mul_sub_two_lt_natCard_psl (d := d) (q := q) hd3 hev
        have hsoc_eq : Nat.card (Subgroup.socle G) =
            Nat.card (_root_.Matrix.ProjectiveSpecialLinearGroup (Fin d)
              (GaloisField q.p q.exponent)) :=
          Nat.card_congr ePSL.toEquiv
        rw [← hcard, ← hsoc_eq] at hlt
        simp only [Nat.add_sub_cancel, show n + 1 - 2 = n - 1 by omega] at hlt
        omega
    · omega
    · have hn27 : n = 27 := by omega
      exact hnot_pp (hn27 ▸ ⟨3, 3, Nat.prime_three.prime, by decide, by decide⟩)
    · rcases eq_or_lt_of_le hk with rfl | hk4
      · rcases hkeq with h | h
        · have hn35 : n = 35 := by omega
          subst hn35
          exact false_of_admissible_pair_of_two_primes (p := 5) (q := 7)
            (by decide) (by decide) (by decide) (by decide) (by decide) hUa hUb hab_ne
        · have hn27 : n = 27 := by omega
          exact hnot_pp (hn27 ▸ ⟨3, 3, Nat.prime_three.prime, by decide, by decide⟩)
      · have hlt := PaperLib.Matrix.mul_sub_one_mul_sub_two_lt_natCard_symplecticGroup
          (k := k) (m := n + 1) hk4 hkeq
        have hsoc_eq : Nat.card (Subgroup.socle G) =
            Nat.card (_root_.Matrix.symplecticGroup (Fin k) (ZMod 2)) := Nat.card_congr eSp.toEquiv
        rw [← hsoc_eq] at hlt
        simp only [Nat.add_sub_cancel, show n + 1 - 2 = n - 1 by omega] at hlt
        omega
    · have hn_eq : n = q.card ^ 3 := by omega
      exact hnot_pp (hn_eq ▸ q.isPrimePow_card.pow (by decide))
    · have hn_eq : n = (2 ^ (2 * k + 1)) ^ 2 := by omega
      have h2n : 2 ∣ n := by
        rw [hn_eq]; exact dvd_pow (dvd_pow_self 2 (by omega)) (by decide)
      exact (Nat.not_odd_iff_even.mpr (even_iff_two_dvd.mpr h2n)) hodd
    · have hn_eq : n = (3 ^ (2 * k + 1)) ^ 3 := by omega
      exact hnot_pp (hn_eq ▸ (Nat.prime_three.isPrimePow.pow (by omega)).pow (by decide))
    · rcases hs with ⟨_, h | h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩
      · omega
      · omega
      · omega
      · have hn21 : n = 21 := by omega
        subst hn21
        exact false_of_admissible_pair_of_two_primes (p := 3) (q := 7)
          (by decide) (by decide) (by decide) (by decide) (by decide) hUa hUb hab_ne
      · have hn22 : n = 22 := by omega
        exact absurd (hn22 ▸ hodd) (by decide)
      · have hn23 : n = 23 := by omega
        exact hnot_pp (hn23 ▸ (by decide : Nat.Prime 23).isPrimePow)
      · have hn175 : n = 175 := by omega
        subst hn175
        exact false_of_admissible_pair_of_two_primes (p := 5) (q := 7)
          (by decide) (by decide) (by decide) (by decide) (by decide) hUa hUb hab_ne
      · have hn275 : n = 275 := by omega
        subst hn275
        exact false_of_admissible_pair_of_two_primes (p := 5) (q := 11)
          (by decide) (by decide) (by decide) (by decide) (by decide) hUa hUb hab_ne

/-- **GCD formulation of $2$-transitivity exclusion**: unconditional exclusion of $2$-transitive
automorphism groups phrased directly with
`1 < Nat.gcd (((a * b : (ZMod n)ˣ) : ZMod n) - 1).val n`. -/
@[megatheorem_corollary]
theorem IsStarter.not_isTwoPretransitive_autGroup_of_perfect_of_one_lt_gcd {n : ℕ} [NeZero n]
    {a b : (ZMod n)ˣ} {Sa Sb : Finset (Sym2 (ZMod n))}
    (hSa : IsStarter Sa) (hSb : IsStarter Sb)
    (hpa : PaperLib.SimpleGraph.IsPerfectOneFactorization
      (⊤ : SimpleGraph (Option (ZMod n))) hSa.factor)
    (hpb : PaperLib.SimpleGraph.IsPerfectOneFactorization
      (⊤ : SimpleGraph (Option (ZMod n))) hSb.factor)
    (ha : PaperLib.ZMod.scalePairFinset a Sa = Sa)
    (hb : PaperLib.ZMod.scalePairFinset b Sb = Sb)
    (hab_ne : a * b ≠ 1) (hab_gcd : 1 < Nat.gcd (((a * b : (ZMod n)ˣ) : ZMod n) - 1).val n) :
    ¬ _root_.MulAction.IsMultiplyPretransitive
        (PaperLib.SimpleGraph.factorizationAutGroup hSa.factor) (Option (ZMod n)) 2 :=
  hSa.not_isTwoPretransitive_autGroup_of_perfect hSb hpa hpb ha hb hab_ne fun h ↦ by
    have := (isUnit_sub_one_iff_gcd_eq_one (a * b)).mp h
    omega

/-! ### standard Lean axioms Concrete `[Nontrivial]` Witnesses -/

section Witnesses

/-- Under standard Lean axioms, witness for `PaperLib.Matrix.mul_sub_one_mul_sub_two_lt_natCard_psl`
(`d = 4`, `q = 3`, `m = 40`) and
`PaperLib.Matrix.mul_sub_one_mul_sub_two_lt_natCard_symplecticGroup` (`k = 4`, `m = 136`). -/
private theorem witness_psl_and_symplectic_order_bounds :
    (have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
     40 * 39 * 38 <
       Nat.card (_root_.Matrix.ProjectiveSpecialLinearGroup (Fin 4) (GaloisField 3 1))) ∧
    136 * 135 * 134 < Nat.card (_root_.Matrix.symplecticGroup (Fin 4) (ZMod 2)) := by
  refine ⟨?_, PaperLib.Matrix.mul_sub_one_mul_sub_two_lt_natCard_symplecticGroup (k := 4) (m := 136)
      (by decide) (Or.inl (by decide))⟩
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let q : TauCeti.PrimePower := ⟨3, 1, Nat.prime_three, by decide⟩
  simpa [q, TauCeti.PrimePower.card_def] using
    PaperLib.Matrix.mul_sub_one_mul_sub_two_lt_natCard_psl (d := 4) (q := q) (by decide)
      ⟨20, by simp [q]⟩

/-- Under standard Lean axioms, witness for
`PaperLib.ZMod.not_isPrimePow_of_admissible_mul_sub_one_not_isUnit` at `n = 91`
with the order-$3$ admissible multipliers `a = 9` and `b = 16` (`9 * 16 = 53`,
`gcd(52, 91) = 13 > 1`). -/
private theorem witness_not_isPrimePow_91_of_admissible : ¬ IsPrimePow 91 := by
  let a : (ZMod 91)ˣ := Units.mkOfMulEqOne (9 : ZMod 91) (81 : ZMod 91) (by decide)
  let b : (ZMod 91)ˣ := Units.mkOfMulEqOne (16 : ZMod 91) (74 : ZMod 91) (by decide)
  have ha3 : a ^ 3 = 1 := Units.ext (by decide)
  have hb3 : b ^ 3 = 1 := Units.ext (by decide)
  have hmem3 : ∀ {u : (ZMod 91)ˣ}, u ^ 3 = 1 → ∀ x ∈ Subgroup.zpowers u,
      x = 1 ∨ x = u ∨ x = u ^ 2 := by
    intro u hu x hx
    obtain ⟨k, rfl⟩ := hx
    dsimp only
    have hrem : k = 3 * (k / 3) + k % 3 := (Int.mul_ediv_add_emod k 3).symm
    have hmod_lt : k % 3 < 3 := Int.emod_lt_of_pos k (by decide)
    have hmod_nn : 0 ≤ k % 3 := Int.emod_nonneg k (by decide)
    have hpow : u ^ k = u ^ (k % 3) := by
      conv_lhs => rw [hrem, zpow_add, zpow_mul, show u ^ (3 : ℤ) = 1 from hu, one_zpow, one_mul]
    rw [hpow]
    have hcases : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
    rcases hcases with h | h | h <;> simp [h]
  have hUa : IsAdmissibleMultiplier (Subgroup.zpowers a) := by
    rw [isAdmissibleMultiplier_iff]
    refine ⟨fun u hu hu1 ↦ ?_, fun hneg ↦ ?_⟩
    · rcases hmem3 ha3 u hu with rfl | rfl | rfl
      · exact absurd rfl hu1
      · exact (isUnit_sub_one_iff_gcd_eq_one a).mpr (by decide)
      · exact (isUnit_sub_one_iff_gcd_eq_one (a ^ 2)).mpr (by decide)
    · rcases hmem3 ha3 (-1) hneg with h | h | h <;>
        exact absurd (congrArg Units.val h) (by decide)
  have hUb : IsAdmissibleMultiplier (Subgroup.zpowers b) := by
    rw [isAdmissibleMultiplier_iff]
    refine ⟨fun u hu hu1 ↦ ?_, fun hneg ↦ ?_⟩
    · rcases hmem3 hb3 u hu with rfl | rfl | rfl
      · exact absurd rfl hu1
      · exact (isUnit_sub_one_iff_gcd_eq_one b).mpr (by decide)
      · exact (isUnit_sub_one_iff_gcd_eq_one (b ^ 2)).mpr (by decide)
    · rcases hmem3 hb3 (-1) hneg with h | h | h <;>
        exact absurd (congrArg Units.val h) (by decide)
  exact not_isPrimePow_of_admissible_mul_sub_one_not_isUnit hUa hUb
    (fun h ↦ absurd (congrArg Units.val h) (by decide))
    (fun h ↦ absurd ((isUnit_sub_one_iff_gcd_eq_one (a * b)).mp h) (by decide))

end Witnesses

end PaperLib.ZMod
