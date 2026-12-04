/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.EulerSystems.Kato.SouleCycleNorm.EulerInvariants

import Mathlib.Tactic.Ring
import TauCeti.RepresentationTheory.Homological.ContCohomology.NatCardComparison
import TauCeti.RepresentationTheory.Homological.ContCohomology.Shapiro.FiniteQuotient
import TauCeti.RepresentationTheory.Induction.FiniteDimensional.Basic

/-!
# Right-Coset Archimedean Mackey Formula and Shapiro Comparison on `Q₀`

This file develops the subgroup-pullback infrastructure on open subgroups `U ≤ Q₀`, establishes the
right-coset archimedean Mackey identity for induced `𝔽_p`-representations, and combines it with
Shapiro's lemma and `coprime_euler_finrank_q0` to prove the global Euler–Poincaré formula for
representations induced from prime-to-`p` subgroups `C ≤ U ⧸ V` (for every prime `p`, including
`p = 2`).

## Main definitions

* `q0ComapOpenSubgroup`: ambient open subgroup of `Q₀` corresponding to the preimage of `C ≤ U ⧸ V`.
* `q0ComapNormalSubgroup`: open normal subgroup corresponding to `V` inside `q0ComapOpenSubgroup`.
* `q0ComapOpenSubgroupEquiv`, `q0ComapQuotEquiv`: canonical continuous subgroup and finite quotient
  isomorphisms identifying `q0ComapOpenSubgroup ⧸ q0ComapNormalSubgroup ≃* C`.

## Main results

* `q0CohomEulerChar_indFDRep_eq`: unconditional equality
  `q0CohomEulerChar = q0ArchEulerFactor` on `QuotInflMod (indFDRep B)` whenever `V' ≤ Q₀⁺` and
  `¬ p ∣ Nat.card C`.

## References

* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., Springer (2008),
  Chapter VIII, §7.
* J.-P. Serre, *Galois Cohomology*, Springer (1997), Chapter II.
-/

public section

noncomputable section

open CategoryTheory Function IntermediateField Module NumberField
open TauCeti TauCeti.ClassFieldTheory TauCeti.ContCohomology TauCeti.ContinuousCohomology
open scoped MonoidAlgebra NumberField Topology

namespace PaperLib.NumberTheory.EulerSystems.Kato.SouleCycleNorm

/-! ### 1. Right-Coset Archimedean Mackey Formula and Shapiro Comparison -/

section ShapiroAndMackey

@[instance_reducible]
private def repDistribMulAction {k G V : Type*} [CommRing k] [Group G] [AddCommGroup V]
    [Module k V] (ρ : Representation k G V) : DistribMulAction G V where
  smul g v := ρ g v
  one_smul v := by change ρ 1 v = v; rw [_root_.map_one]; rfl
  mul_smul g h v := by change ρ (g * h) v = ρ g (ρ h v); rw [_root_.map_mul]; rfl
  smul_zero g := map_zero (ρ g)
  smul_add g x y := map_add (ρ g) x y

private theorem finrank_indFDRep_sub_fixed_eq {p : ℕ} [Fact p.Prime] {G : Type} [Group G] [Finite G]
    (C : Subgroup G) (B : FDRep (ZMod p) C) (c : G) (hc : c * c = 1) :
    let Q := Quotient (QuotientGroup.rightRel C)
    let σ : Q → Q := fun q ↦ Quotient.mk'' (q.out * c)
    let _ : Fintype Q := Fintype.ofFinite Q
    let _ := Classical.decEq Q
    let Q_fix := Finset.univ.filter fun q : Q ↦ σ q = q
    let ι := Fintype.equivFin Q
    let Q_lo := Finset.univ.filter fun q : Q ↦ ι q < ι (σ q)
    (finrank (ZMod p) (indFDRep B) : ℤ) -
        finrank (ZMod p) (@fixedSubspaceOfSMul p _ G (indFDRep B) _ _ _
          (repDistribMulAction (indFDRep B).ρ) c) =
      (∑ q ∈ Q_fix, ((finrank (ZMod p) B : ℤ) -
          finrank (ZMod p) (@fixedSubspaceOfSMul p _ C B _ _ _
            (repDistribMulAction B.ρ)
            (TauCeti.Rep.rightCosetFactor (S := C) (q.out * c))))) +
        (Q_lo.card : ℤ) * (finrank (ZMod p) B : ℤ) := by
  let Q := Quotient (QuotientGroup.rightRel C)
  let σ : Q → Q := fun q ↦ Quotient.mk'' (q.out * c)
  let _ : Fintype Q := Fintype.ofFinite Q
  let _ := Classical.decEq Q
  let ι := Fintype.equivFin Q
  let Q_fix := Finset.univ.filter fun q : Q ↦ σ q = q
  let Q_lo := Finset.univ.filter fun q : Q ↦ ι q < ι (σ q)
  let Q_hi := Finset.univ.filter fun q : Q ↦ ι (σ q) < ι q
  have hσ_invol : ∀ q : Q, σ (σ q) = q := fun q ↦ by
    have hmul := TauCeti.Rep.rightCosetFactor_mul_out (S := C) (q.out * c)
    have h1 : (TauCeti.Rep.rightCosetFactor (S := C) (q.out * c) : G) * ((σ q).out * c) =
        q.out := by
      rw [← mul_assoc, hmul, mul_assoc, hc, mul_one]
    calc
      σ (σ q) = Quotient.mk'' ((σ q).out * c) := rfl
      _ = Quotient.mk'' ((TauCeti.Rep.rightCosetFactor (S := C) (q.out * c) : G) *
            ((σ q).out * c)) := (TauCeti.Rep.rightCoset_mk_mul _ _).symm
      _ = Quotient.mk'' q.out := congrArg Quotient.mk'' h1
      _ = q := Quotient.out_eq' q
  have hfac_inv : ∀ q : Q,
      TauCeti.Rep.rightCosetFactor (S := C) (q.out * c) *
        TauCeti.Rep.rightCosetFactor (S := C) ((σ q).out * c) = 1 := fun q ↦ by
    apply Subtype.ext
    have h1 := TauCeti.Rep.rightCosetFactor_mul_out (S := C) (q.out * c)
    have h2 : (TauCeti.Rep.rightCosetFactor (S := C) ((σ q).out * c) : G) * (σ (σ q)).out =
        (σ q).out * c := TauCeti.Rep.rightCosetFactor_mul_out (S := C) ((σ q).out * c)
    rw [hσ_invol q] at h2
    have h3 : ((TauCeti.Rep.rightCosetFactor (S := C) (q.out * c) : G) *
        (TauCeti.Rep.rightCosetFactor (S := C) ((σ q).out * c) : G)) * q.out = 1 * q.out := by
      rw [mul_assoc, h2, ← mul_assoc, h1, mul_assoc, hc, mul_one, one_mul]
    exact mul_right_cancel h3
  have hcard_hi : Q_hi.card = Q_lo.card := by
    refine Finset.card_bij (fun q _ ↦ σ q) (fun q hq ↦ ?_) (fun q₁ _ q₂ _ h ↦ ?_) (fun q hq ↦ ?_)
    · simp only [Q_hi, Q_lo, Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
      rwa [hσ_invol]
    · have h' := congrArg σ h
      rwa [hσ_invol, hσ_invol] at h'
    · refine ⟨σ q, ?_, hσ_invol q⟩
      simp only [Q_hi, Q_lo, Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
      rwa [hσ_invol]
  have hcard_Q : Fintype.card Q = Q_fix.card + 2 * Q_lo.card := by
    have hunion : (Finset.univ : Finset Q) = Q_fix ∪ (Q_lo ∪ Q_hi) := by
      ext q
      simp only [Finset.mem_univ, Finset.mem_union, Q_fix, Q_lo, Q_hi, Finset.mem_filter,
        true_and, true_iff]
      rcases lt_trichotomy (ι q) (ι (σ q)) with hlt | heq | hgt
      · exact Or.inr (Or.inl hlt)
      · exact Or.inl (ι.injective heq).symm
      · exact Or.inr (Or.inr hgt)
    have hd1 : Disjoint Q_fix (Q_lo ∪ Q_hi) := Finset.disjoint_left.mpr fun q h1 h2 ↦ by
      simp only [Q_fix, Q_lo, Q_hi, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
        true_and] at h1 h2
      rw [h1] at h2
      rcases h2 with h | h <;> exact lt_irrefl _ h
    have hd2 : Disjoint Q_lo Q_hi := Finset.disjoint_left.mpr fun q h1 h2 ↦ by
      simp only [Q_lo, Q_hi, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      exact lt_asymm h1 h2
    calc
      Fintype.card Q = (Finset.univ : Finset Q).card := rfl
      _ = (Q_fix ∪ (Q_lo ∪ Q_hi)).card := congrArg Finset.card hunion
      _ = Q_fix.card + (Q_lo.card + Q_hi.card) := by
        rw [Finset.card_union_of_disjoint hd1, Finset.card_union_of_disjoint hd2]
      _ = Q_fix.card + 2 * Q_lo.card := by omega
  let ePi : indFDRep B ≃ₗ[ZMod p] (Q → B) :=
    (indFDRepForgetEquiv B).toLinearEquiv.trans
      (TauCeti.Rep.indSubtypeEquivPi ((forget₂ (FDRep (ZMod p) C) (Rep (ZMod p) C)).obj B))
  have hePi_c : ∀ (x : indFDRep B) (q : Q),
      ePi ((indFDRep B).ρ c x) q =
        B.ρ (TauCeti.Rep.rightCosetFactor (S := C) (q.out * c)) (ePi x (σ q)) := fun x q ↦ by
    change TauCeti.Rep.indSubtypeEquivPi _
        ((indFDRepForgetEquiv B).toLinearEquiv ((indFDRep B).ρ c x)) q =
      B.ρ (TauCeti.Rep.rightCosetFactor (S := C) (q.out * c))
        (TauCeti.Rep.indSubtypeEquivPi _ ((indFDRepForgetEquiv B).toLinearEquiv x) (σ q))
    have heq : (indFDRepForgetEquiv B).toLinearEquiv ((indFDRep B).ρ c x) =
        (Rep.ind C.subtype ((forget₂ (FDRep (ZMod p) C) (Rep (ZMod p) C)).obj B)).ρ c
          ((indFDRepForgetEquiv B).toLinearEquiv x) :=
      LinearMap.congr_fun ((indFDRepForgetEquiv B).isIntertwining' c) x
    exact (congrArg (fun z ↦ TauCeti.Rep.indSubtypeEquivPi _ z q) heq).trans
      (TauCeti.Rep.indSubtypeEquivPi_ρ_apply _ c _ q)
  let _ : DistribMulAction G (indFDRep B) := repDistribMulAction (indFDRep B).ρ
  let _ : DistribMulAction C B := repDistribMulAction B.ρ
  let FixA := @fixedSubspaceOfSMul p _ G (indFDRep B) _ _ _ (repDistribMulAction (indFDRep B).ρ) c
  let FixB (q : Q_fix) :=
    @fixedSubspaceOfSMul p _ C B _ _ _ (repDistribMulAction B.ρ)
      (TauCeti.Rep.rightCosetFactor (S := C) (q.1.out * c))
  let Target := (∀ q : Q_fix, FixB q) × (Q_lo → B)
  let toT : FixA →ₗ[ZMod p] Target :=
    { toFun := fun x ↦
        (fun q ↦ ⟨ePi x.1 q.1, (mem_fixedSubspaceOfSMul_iff _ _).mpr <| by
            change B.ρ (TauCeti.Rep.rightCosetFactor (S := C) (q.1.out * c)) (ePi x.1 q.1) =
              ePi x.1 q.1
            have hq : σ q.1 = q.1 := (Finset.mem_filter.mp q.2).2
            have hx : (indFDRep B).ρ c x.1 = x.1 := (mem_fixedSubspaceOfSMul_iff _ _).mp x.2
            have h2 := hePi_c x.1 q.1
            rw [hq, hx] at h2
            exact h2.symm⟩,
         fun q ↦ ePi x.1 q.1)
      map_add' := fun x y ↦ Prod.ext
        (funext fun q ↦ Subtype.ext <| by
          change ePi (x.1 + y.1) q.1 = ePi x.1 q.1 + ePi y.1 q.1
          rw [_root_.map_add, Pi.add_apply])
        (funext fun q ↦ by
          change ePi (x.1 + y.1) q.1 = ePi x.1 q.1 + ePi y.1 q.1
          rw [_root_.map_add, Pi.add_apply])
      map_smul' := fun r x ↦ Prod.ext
        (funext fun q ↦ Subtype.ext <| by
          change ePi (r • x.1) q.1 = r • ePi x.1 q.1
          rw [_root_.map_smul, Pi.smul_apply])
        (funext fun q ↦ by
          change ePi (r • x.1) q.1 = r • ePi x.1 q.1
          rw [_root_.map_smul, Pi.smul_apply]) }
  let fromT_fun (t : Target) (q : Q) : B :=
    if h1 : q ∈ Q_fix then (t.1 ⟨q, h1⟩).1
    else if h2 : q ∈ Q_lo then t.2 ⟨q, h2⟩
    else B.ρ (TauCeti.Rep.rightCosetFactor (S := C) (q.out * c))
      (t.2 ⟨σ q, by
        simp only [Q_fix, Q_lo, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2 ⊢
        rw [hσ_invol]
        rcases lt_trichotomy (ι q) (ι (σ q)) with hlt | heq | hgt
        · exact absurd hlt h2
        · exact absurd (ι.injective heq).symm h1
        · exact hgt⟩)
  have hfromT_fix : ∀ (t : Target) (q : Q),
      B.ρ (TauCeti.Rep.rightCosetFactor (S := C) (q.out * c)) (fromT_fun t (σ q)) =
        fromT_fun t q := fun t q ↦ by
    by_cases h1 : q ∈ Q_fix
    · have hq : σ q = q := (Finset.mem_filter.mp h1).2
      simp only [fromT_fun, hq, dite_eq_left h1]
      exact (mem_fixedSubspaceOfSMul_iff _ _).mp (t.1 ⟨q, h1⟩).2
    · by_cases h2 : q ∈ Q_lo
      · have hσ1 : σ q ∉ Q_fix := fun h ↦ h1 (by
          simp only [Q_fix, Finset.mem_filter, Finset.mem_univ, true_and] at h ⊢
          have h' := h
          rw [hσ_invol] at h'
          exact h'.symm)
        have hσ2 : σ q ∉ Q_lo := fun h ↦ by
          simp only [Q_lo, Finset.mem_filter, Finset.mem_univ, true_and] at h2 h
          rw [hσ_invol] at h
          exact lt_asymm h2 h
        simp only [fromT_fun, dite_eq_right h1, dite_eq_left h2, dite_eq_right hσ1,
          dite_eq_right hσ2]
        have hmul_app : ∀ (a b : C) (v : B), B.ρ a (B.ρ b v) = B.ρ (a * b) v := fun a b v ↦ by
          rw [_root_.map_mul]
          rfl
        rw [hmul_app, hfac_inv q, _root_.map_one]
        change t.2 ⟨σ (σ q), _⟩ = t.2 ⟨q, h2⟩
        exact congrArg t.2 (Subtype.ext (hσ_invol q))
      · have hσ1 : σ q ∉ Q_fix := fun h ↦ h1 (by
          simp only [Q_fix, Finset.mem_filter, Finset.mem_univ, true_and] at h ⊢
          have h' := h
          rw [hσ_invol] at h'
          exact h'.symm)
        have hσ2 : σ q ∈ Q_lo := by
          simp only [Q_fix, Q_lo, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2 ⊢
          rw [hσ_invol]
          rcases lt_trichotomy (ι q) (ι (σ q)) with hlt | heq | hgt
          · exact absurd hlt h2
          · exact absurd (ι.injective heq).symm h1
          · exact hgt
        simp only [fromT_fun, dite_eq_right h1, dite_eq_right h2, dite_eq_right hσ1,
          dite_eq_left hσ2]
  let fromT : Target →ₗ[ZMod p] FixA :=
    { toFun := fun t ↦ ⟨ePi.symm (fromT_fun t), (mem_fixedSubspaceOfSMul_iff _ _).mpr <| by
        change (indFDRep B).ρ c (ePi.symm (fromT_fun t)) = ePi.symm (fromT_fun t)
        apply ePi.injective
        funext q
        rw [hePi_c, ePi.apply_symm_apply]
        exact hfromT_fix t q⟩
      map_add' := fun t₁ t₂ ↦ Subtype.ext <| ePi.injective <| funext fun q ↦ by
        change ePi (ePi.symm (fromT_fun (t₁ + t₂))) q =
          ePi (ePi.symm (fromT_fun t₁) + ePi.symm (fromT_fun t₂)) q
        rw [_root_.map_add, Pi.add_apply, ePi.apply_symm_apply, ePi.apply_symm_apply,
          ePi.apply_symm_apply]
        dsimp only [fromT_fun]
        split_ifs
        · rfl
        · rfl
        · exact _root_.map_add (B.ρ _) _ _
      map_smul' := fun r t ↦ Subtype.ext <| ePi.injective <| funext fun q ↦ by
        change ePi (ePi.symm (fromT_fun (r • t))) q = ePi (r • ePi.symm (fromT_fun t)) q
        rw [_root_.map_smul, Pi.smul_apply, ePi.apply_symm_apply, ePi.apply_symm_apply]
        dsimp only [fromT_fun]
        split_ifs
        · rfl
        · rfl
        · exact _root_.map_smul (B.ρ _) r _ }
  let eFix : FixA ≃ₗ[ZMod p] Target :=
    { toT with
      invFun := fromT
      left_inv := fun x ↦ Subtype.ext <| ePi.injective <| funext fun q ↦ by
        change ePi (ePi.symm (fromT_fun (toT x))) q = ePi x q
        rw [ePi.apply_symm_apply]
        dsimp only [fromT_fun, toT]
        split_ifs with h1 h2
        · rfl
        · rfl
        · change B.ρ (TauCeti.Rep.rightCosetFactor (S := C) (q.out * c)) (ePi x.1 (σ q)) =
            ePi x.1 q
          have hx : (indFDRep B).ρ c x.1 = x.1 := (mem_fixedSubspaceOfSMul_iff _ _).mp x.2
          rw [← hePi_c x.1 q, hx]
      right_inv := fun t ↦ Prod.ext
        (funext fun q ↦ Subtype.ext <| by
          change ePi (ePi.symm (fromT_fun t)) q.1 = (t.1 q).1
          rw [ePi.apply_symm_apply]
          simp [fromT_fun, q.2])
        (funext fun q ↦ by
          change ePi (ePi.symm (fromT_fun t)) q.1 = t.2 q
          rw [ePi.apply_symm_apply]
          have hnf : q.1 ∉ Q_fix := fun hf ↦ by
            have hq : σ q.1 = q.1 := (Finset.mem_filter.mp hf).2
            have hlt : ι q.1 < ι (σ q.1) := (Finset.mem_filter.mp q.2).2
            rw [hq] at hlt
            exact lt_irrefl _ hlt
          simp [fromT_fun, hnf, q.2]) }
  have hdimA : finrank (ZMod p) (indFDRep B) =
      (Q_fix.card + 2 * Q_lo.card) * finrank (ZMod p) B := by
    rw [ePi.finrank_eq, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, smul_eq_mul,
      hcard_Q]
  have hdimFix : finrank (ZMod p) FixA =
      (∑ q ∈ Q_fix, finrank (ZMod p) (@fixedSubspaceOfSMul p _ C B _ _ _
        (repDistribMulAction B.ρ)
        (TauCeti.Rep.rightCosetFactor (S := C) (q.out * c)))) +
        Q_lo.card * finrank (ZMod p) B := by
    rw [eFix.finrank_eq, Module.finrank_prod, Module.finrank_pi_fintype, Module.finrank_pi_fintype,
      Finset.sum_const, Finset.card_univ, Fintype.card_coe, smul_eq_mul,
      ← Finset.sum_coe_sort Q_fix]
  have hsum_fix : (∑ q ∈ Q_fix, ((finrank (ZMod p) B : ℤ) -
      finrank (ZMod p) (@fixedSubspaceOfSMul p _ C B _ _ _ (repDistribMulAction B.ρ)
        (TauCeti.Rep.rightCosetFactor (S := C) (q.out * c))))) =
      (Q_fix.card : ℤ) * (finrank (ZMod p) B : ℤ) -
        ∑ q ∈ Q_fix, (finrank (ZMod p) (@fixedSubspaceOfSMul p _ C B _ _ _
          (repDistribMulAction B.ρ)
          (TauCeti.Rep.rightCosetFactor (S := C) (q.out * c))) : ℤ) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  dsimp only
  rw [hdimA, hdimFix, hsum_fix]
  push_cast
  ring

/-- Open subgroup of `Q₀` corresponding to the preimage of `C ≤ U ⧸ V` inside `U`. -/
def q0ComapOpenSubgroup (p N : ℕ)
    (U : OpenSubgroup (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N))
    (V : OpenNormalSubgroup U.toSubgroup) (C : Subgroup (U.toSubgroup ⧸ V.toSubgroup)) :
    OpenSubgroup (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N) :=
  openSubgroupMap U
    ⟨C.comap (QuotientGroup.mk' V.toSubgroup),
      (isOpen_discrete (C : Set (U.toSubgroup ⧸ V.toSubgroup))).preimage
        QuotientGroup.continuous_mk⟩

/-- Membership criterion for `q0ComapOpenSubgroup p N U V C`. -/
theorem mem_q0ComapOpenSubgroup_iff (p N : ℕ)
    (U : OpenSubgroup (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N))
    (V : OpenNormalSubgroup U.toSubgroup) (C : Subgroup (U.toSubgroup ⧸ V.toSubgroup))
    (g : TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N) :
    g ∈ q0ComapOpenSubgroup p N U V C ↔
      ∃ u : U.toSubgroup, QuotientGroup.mk u ∈ C ∧ u.1 = g := by
  exact mem_openSubgroupMap_iff U _ g

/-- The pullback open subgroup `q0ComapOpenSubgroup p N U V C` is contained in `U`. -/
theorem q0ComapOpenSubgroup_le (p N : ℕ)
    (U : OpenSubgroup (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N))
    (V : OpenNormalSubgroup U.toSubgroup) (C : Subgroup (U.toSubgroup ⧸ V.toSubgroup)) :
    q0ComapOpenSubgroup p N U V C ≤ U :=
  openSubgroupMap_le U _

/-- Open normal subgroup corresponding to `V` inside `q0ComapOpenSubgroup p N U V C`. -/
def q0ComapNormalSubgroup (p N : ℕ)
    (U : OpenSubgroup (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N))
    (V : OpenNormalSubgroup U.toSubgroup) (C : Subgroup (U.toSubgroup ⧸ V.toSubgroup)) :
    OpenNormalSubgroup (q0ComapOpenSubgroup p N U V C).toSubgroup where
  toSubgroup := (openSubgroupMap U V.toOpenSubgroup).toSubgroup.comap
    (q0ComapOpenSubgroup p N U V C).toSubgroup.subtype
  isOpen' := (openSubgroupMap U V.toOpenSubgroup).isOpen.preimage continuous_subtype_val
  isNormal' := ⟨fun n hn g ↦ by
    obtain ⟨un, _, hun_eq⟩ := (mem_openSubgroupMap_iff U _ n.1).mp n.2
    obtain ⟨ug, _, hug_eq⟩ := (mem_openSubgroupMap_iff U _ g.1).mp g.2
    obtain ⟨vn, hvn_mem, hvn_eq⟩ := (mem_openSubgroupMap_iff U V.toOpenSubgroup n.1).mp hn
    have hvn_eq' : vn = un := Subtype.ext (hvn_eq.trans hun_eq.symm)
    refine (mem_openSubgroupMap_iff U V.toOpenSubgroup _).mpr
      ⟨ug * vn * ug⁻¹, V.isNormal'.conj_mem vn hvn_mem ug, ?_⟩
    change (ug * vn * ug⁻¹ : U.toSubgroup).1 = g.1 * n.1 * g.1⁻¹
    rw [Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv, hug_eq, hvn_eq', hun_eq]⟩

/-- The ambient image of `q0ComapNormalSubgroup p N U V C` in `Q₀` equals `openSubgroupMap U V`. -/
@[simp]
theorem openSubgroupMap_q0ComapNormalSubgroup (p N : ℕ)
    (U : OpenSubgroup (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N))
    (V : OpenNormalSubgroup U.toSubgroup) (C : Subgroup (U.toSubgroup ⧸ V.toSubgroup)) :
    openSubgroupMap (q0ComapOpenSubgroup p N U V C)
        (q0ComapNormalSubgroup p N U V C).toOpenSubgroup =
      openSubgroupMap U V.toOpenSubgroup := by
  ext x
  change x ∈ (openSubgroupMap (q0ComapOpenSubgroup p N U V C)
      (q0ComapNormalSubgroup p N U V C).toOpenSubgroup).toSubgroup ↔
    x ∈ (openSubgroupMap U V.toOpenSubgroup).toSubgroup
  rw [mem_openSubgroupMap_iff]
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact hw
  · intro hx
    obtain ⟨v, hv, rfl⟩ := (mem_openSubgroupMap_iff U V.toOpenSubgroup x).mp hx
    have hvC : v ∈ C.comap (QuotientGroup.mk' V.toSubgroup) := by
      change QuotientGroup.mk v ∈ C
      rw [(QuotientGroup.eq_one_iff v).mpr hv]
      exact C.one_mem
    have hmem : v.1 ∈ (q0ComapOpenSubgroup p N U V C).toSubgroup :=
      (mem_openSubgroupMap_iff U _ v.1).mpr ⟨v, hvC, rfl⟩
    exact ⟨⟨v.1, hmem⟩, (mem_openSubgroupMap_iff U V.toOpenSubgroup v.1).mpr ⟨v, hv, rfl⟩, rfl⟩

/-- Canonical continuous isomorphism `C.comap mk' ≃ₜ* q0ComapOpenSubgroup p N U V C`. -/
def q0ComapOpenSubgroupEquiv (p N : ℕ)
    (U : OpenSubgroup (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N))
    (V : OpenNormalSubgroup U.toSubgroup) (C : Subgroup (U.toSubgroup ⧸ V.toSubgroup)) :
    (C.comap (QuotientGroup.mk' V.toSubgroup)) ≃ₜ* (q0ComapOpenSubgroup p N U V C).toSubgroup :=
  openSubgroupMapEquiv U
    ⟨C.comap (QuotientGroup.mk' V.toSubgroup),
      (isOpen_discrete (C : Set (U.toSubgroup ⧸ V.toSubgroup))).preimage
        QuotientGroup.continuous_mk⟩

/-- Canonical quotient isomorphism `(q0ComapOpenSubgroup ⧸ q0ComapNormalSubgroup) ≃* C`. -/
def q0ComapQuotEquiv (p N : ℕ)
    (U : OpenSubgroup (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N))
    (V : OpenNormalSubgroup U.toSubgroup) (C : Subgroup (U.toSubgroup ⧸ V.toSubgroup)) :
    ((q0ComapOpenSubgroup p N U V C).toSubgroup ⧸
        (q0ComapNormalSubgroup p N U V C).toSubgroup) ≃* C := by
  let UC := q0ComapOpenSubgroup p N U V C
  let VC := q0ComapNormalSubgroup p N U V C
  let eUC := q0ComapOpenSubgroupEquiv p N U V C
  let φ : UC.toSubgroup →* C :=
    ((QuotientGroup.mk' V.toSubgroup).subgroupComap C).comp eUC.symm.toMonoidHom
  have hker : φ.ker = VC.toSubgroup := by
    ext g
    rw [MonoidHom.mem_ker, Subtype.ext_iff]
    change QuotientGroup.mk (eUC.symm g).1 = 1 ↔
      g.1 ∈ (openSubgroupMap U V.toOpenSubgroup).toSubgroup
    rw [QuotientGroup.eq_one_iff, mem_openSubgroupMap_iff]
    have heUC_val : ∀ g : UC.toSubgroup, ((eUC.symm g).1 : U.toSubgroup).1 = g.1 := fun g ↦ by
      have h1 := congrArg Subtype.val (eUC.apply_symm_apply g)
      have h2 := openSubgroupMapEquiv_apply_val U
        ⟨C.comap (QuotientGroup.mk' V.toSubgroup),
          (isOpen_discrete (C : Set (U.toSubgroup ⧸ V.toSubgroup))).preimage
            QuotientGroup.continuous_mk⟩ (eUC.symm g)
      exact h2.symm.trans h1
    constructor
    · intro hmem
      exact ⟨(eUC.symm g).1, hmem, heUC_val g⟩
    · rintro ⟨v, hv, hvg⟩
      have heq : (eUC.symm g).1 = v := Subtype.ext ((heUC_val g).trans hvg.symm)
      rwa [heq]
  have hsurj : Surjective φ := fun c ↦ by
    obtain ⟨u, hu⟩ := QuotientGroup.mk_surjective c.1
    refine ⟨eUC ⟨u, by change QuotientGroup.mk u ∈ C; rw [hu]; exact c.2⟩, Subtype.ext ?_⟩
    change QuotientGroup.mk (eUC.symm (eUC _)).1 = c.1
    rw [eUC.symm_apply_apply]
    exact hu
  exact (QuotientGroup.quotientMulEquivOfEq hker.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective φ hsurj)

/-- Value of `q0ComapQuotEquiv` on the coset of `q0ComapOpenSubgroupEquiv u`. -/
@[simp]
theorem q0ComapQuotEquiv_mk (p N : ℕ)
    (U : OpenSubgroup (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N))
    (V : OpenNormalSubgroup U.toSubgroup) (C : Subgroup (U.toSubgroup ⧸ V.toSubgroup))
    (u : C.comap (QuotientGroup.mk' V.toSubgroup)) :
    (q0ComapQuotEquiv p N U V C (QuotientGroup.mk (q0ComapOpenSubgroupEquiv p N U V C u)) :
      U.toSubgroup ⧸ V.toSubgroup) = QuotientGroup.mk u.1 := by
  change QuotientGroup.mk ((q0ComapOpenSubgroupEquiv p N U V C).symm
    (q0ComapOpenSubgroupEquiv p N U V C u)).1 = QuotientGroup.mk u.1
  rw [(q0ComapOpenSubgroupEquiv p N U V C).symm_apply_apply]

private theorem natCard_cohom_quotInflMod_indFDRep_eq {p : ℕ} [Fact p.Prime]
    {G H : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [TotallyDisconnectedSpace G] [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    (V : OpenNormalSubgroup G) (C : Subgroup (G ⧸ V.toSubgroup)) (B : FDRep (ZMod p) C)
    (W : OpenNormalSubgroup H) (eH : C.comap (QuotientGroup.mk' V.toSubgroup) ≃ₜ* H)
    (eQ : H ⧸ W.toSubgroup ≃* C)
    (heQ : ∀ u : C.comap (QuotientGroup.mk' V.toSubgroup),
      eQ (QuotientGroup.mk (eH u)) = (QuotientGroup.mk' V.toSubgroup).subgroupComap C u)
    (n : ℕ) :
    Nat.card (continuousCohomology n (ofDiscreteModule ℤ G (QuotInflMod (indFDRep B)))) =
      Nat.card (continuousCohomology n
        (ofDiscreteModule ℤ H (QuotInflMod (FDRep.of (B.ρ.comp eQ.toMonoidHom))))) := by
  let BRep : Rep (ZMod p) C := (forget₂ (FDRep (ZMod p) C) (Rep (ZMod p) C)).obj B
  let Xind : TopRep (ZMod p) G :=
    TopRep.res (QuotientGroup.mk' V.toSubgroup)
      (discreteTopRep (ZMod p) (G ⧸ V.toSubgroup) (Rep.ind C.subtype BRep))
  let _ : DiscreteTopology Xind.V :=
    inferInstanceAs (DiscreteTopology (discreteTopRep (ZMod p) _ (Rep.ind C.subtype BRep)).V)
  let _ : DistribMulAction G Xind.V := TopRep.distribMulAction Xind
  have _ : ContinuousSMul G Xind.V :=
    continuousSMul_iff_stabilizer_isOpen.mpr fun x ↦
      Subgroup.isOpen_mono (fun u hu ↦ by
        change (Rep.ind C.subtype BRep).ρ (QuotientGroup.mk u) x = x
        rw [(QuotientGroup.eq_one_iff u).mpr hu, _root_.map_one]
        rfl) V.isOpen
  have hcard_L : Nat.card (continuousCohomology n
        (ofDiscreteModule ℤ G (QuotInflMod (indFDRep B)))) =
      Nat.card (continuousCohomology n Xind) := by
    have e1 := ofDiscreteModuleRestrictScalarsIntEquiv Xind n
    let eId0 : QuotInflMod (indFDRep B) ≃ₗ[ℤ]
        ((forget₂ (FDRep (ZMod p) (G ⧸ V.toSubgroup))
          (Rep (ZMod p) (G ⧸ V.toSubgroup))).obj (indFDRep B)).V :=
      { toFun := id, invFun := id, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
        map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    let eInd : QuotInflMod (indFDRep B) ≃ₗ[ℤ] Xind.V :=
      eId0.trans (indFDRepForgetEquiv B).toLinearEquiv.toAddEquiv.toIntLinearEquiv
    have hbij := ContinuousCohomology.map_ofDiscreteModulePair_bijective_of_continuousMulEquiv
      (ContinuousMulEquiv.refl G) eInd (fun u x ↦ by
        change (indFDRepForgetEquiv B).toLinearEquiv ((indFDRep B).ρ (QuotientGroup.mk u) x) =
          (Rep.ind C.subtype BRep).ρ (QuotientGroup.mk u) ((indFDRepForgetEquiv B).toLinearEquiv x)
        exact LinearMap.congr_fun
          ((indFDRepForgetEquiv B).isIntertwining' (QuotientGroup.mk u)) x) n
    exact (Nat.card_congr (Equiv.ofBijective _ hbij)).trans (Nat.card_congr e1.toEquiv)
  have hcard_S : Nat.card (continuousCohomology n Xind) =
      Nat.card (continuousCohomology n (comapInflation V C BRep).obj) :=
    natCard_continuousCohomology_ind_inflation (R := ZMod p) (G := G) BRep n
  have _ : DiscreteTopology (comapInflation V C BRep).obj.V :=
    (comapInflation V C BRep).property.discreteTopology
  let _ : DistribMulAction (C.comap (QuotientGroup.mk' V.toSubgroup))
      (comapInflation V C BRep).obj.V := TopRep.distribMulAction (comapInflation V C BRep).obj
  have _ : ContinuousSMul (C.comap (QuotientGroup.mk' V.toSubgroup))
      (comapInflation V C BRep).obj.V :=
    (comapInflation V C BRep).property.continuousSMul
  let B_H : FDRep (ZMod p) (H ⧸ W.toSubgroup) := FDRep.of (B.ρ.comp eQ.toMonoidHom)
  have hcard_R : Nat.card (continuousCohomology n (comapInflation V C BRep).obj) =
      Nat.card (continuousCohomology n (ofDiscreteModule ℤ H (QuotInflMod B_H))) := by
    have e2 := ofDiscreteModuleRestrictScalarsIntEquiv (comapInflation V C BRep).obj n
    let eId : QuotInflMod B_H ≃ₗ[ℤ] BRep.V :=
      { toFun := id, invFun := id, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
        map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    let eBH : QuotInflMod B_H ≃ₗ[ℤ] (comapInflation V C BRep).obj.V :=
      eId.trans (comapInflationLinearEquiv BRep).symm.toAddEquiv.toIntLinearEquiv
    have hbij := ContinuousCohomology.map_ofDiscreteModulePair_bijective_of_continuousMulEquiv
      eH eBH (fun u x ↦ by
        change (comapInflationLinearEquiv BRep).symm (B.ρ (eQ (QuotientGroup.mk (eH u))) x) =
          (comapInflation V C BRep).obj.ρ u ((comapInflationLinearEquiv BRep).symm x)
        exact (congrArg (comapInflationLinearEquiv BRep).symm
          (congrArg (fun g ↦ B.ρ g x) (heQ u))).trans
          (comapInflation_ρ_comapInflationLinearEquiv_symm_apply BRep u x).symm) n
    exact (Nat.card_congr e2.symm.toEquiv).trans (Nat.card_congr (Equiv.ofBijective _ hbij).symm)
  exact hcard_L.trans (hcard_S.trans hcard_R)

private theorem q0CohomEulerChar_eq_arch_of_coprime (p N : ℕ) [Fact p.Prime] (hN : 0 < N)
    (U : OpenSubgroup (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N))
    (V : OpenNormalSubgroup U.toSubgroup)
    (hVplus : openSubgroupMap U V.toOpenSubgroup ≤ q0PlusOpenSubgroup p N)
    (hcop : V.toSubgroup.index.Coprime p)
    (A : FDRep (ZMod p) (U.toSubgroup ⧸ V.toSubgroup)) :
    q0CohomEulerChar p N hN U (QuotInflMod A) (isAddPGroup_of_module_zmod p) =
      q0ArchEulerFactor p N U (QuotInflMod A) := by
  apply Subtype.ext
  apply Units.ext
  rw [q0CohomEulerChar_eq_zpow_finrank, q0ArchEulerFactor_eq_zpow_sum, archimedeanEulerSum_eq]
  exact congrArg ((p : ℚ) ^ ·) (coprime_euler_finrank_q0 p N hN U V hVplus hcop A)

private theorem finrank_indFDRep_eq {p : ℕ} [Fact p.Prime] {G : Type} [Group G] [Finite G]
    (C : Subgroup G) (B : FDRep (ZMod p) C) :
    finrank (ZMod p) (indFDRep B) =
      Nat.card (Quotient (QuotientGroup.rightRel C)) * finrank (ZMod p) B := by
  let _ : Fintype (Quotient (QuotientGroup.rightRel C)) := Fintype.ofFinite _
  have h1 : finrank (ZMod p) (indFDRep B) =
      finrank (ZMod p) (Quotient (QuotientGroup.rightRel C) → B) :=
    ((indFDRepForgetEquiv B).toLinearEquiv.trans (TauCeti.Rep.indSubtypeEquivPi _)).finrank_eq
  rw [h1, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, smul_eq_mul,
    Nat.card_eq_fintype_card]

private def quotInflModLinearEquiv {G : Type} [Group G] {V : Subgroup G} [V.Normal] {p : ℕ}
    (A : FDRep (ZMod p) (G ⧸ V)) : QuotInflMod A ≃ₗ[ZMod p] A where
  toFun := id
  invFun := id
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def pullFDRepEquiv {p : ℕ} {G H : Type} [Group G] [Group H] (e : G ≃* H)
    (B : FDRep (ZMod p) H) : FDRep.of (B.ρ.comp e.toMonoidHom) ≃ₗ[ZMod p] B where
  toFun := id
  invFun := id
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem q0ArchFiber_real_dim_eq (p N : ℕ) [Fact p.Prime]
    (U UC : OpenSubgroup (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N))
    (V : OpenNormalSubgroup U.toSubgroup) (VC : OpenNormalSubgroup UC.toSubgroup)
    (C : Subgroup (U.toSubgroup ⧸ V.toSubgroup))
    (eUC : C.comap (QuotientGroup.mk' V.toSubgroup) ≃ₜ* UC.toSubgroup)
    (heUC_val : ∀ u : C.comap (QuotientGroup.mk' V.toSubgroup), (eUC u : _).1 = u.1.1)
    (eQ : UC.toSubgroup ⧸ VC.toSubgroup ≃* C)
    (heQ : ∀ u : C.comap (QuotientGroup.mk' V.toSubgroup),
      (eQ (QuotientGroup.mk (eUC u)) : U.toSubgroup ⧸ V.toSubgroup) = QuotientGroup.mk u.1)
    (B : FDRep (ZMod p) C)
    (B_UC : FDRep (ZMod p) (UC.toSubgroup ⧸ VC.toSubgroup))
    (eB : QuotInflMod B_UC ≃ₗ[ZMod p] B)
    (heB : ∀ (u : UC.toSubgroup) (x : QuotInflMod B_UC),
      eB (u • x) = B.ρ (eQ (QuotientGroup.mk u)) (eB x))
    (v : InfinitePlace (q0FixedField p N U)) (hv : v.IsReal)
    (q : Quotient (QuotientGroup.rightRel C))
    (liftQ : Quotient (QuotientGroup.rightRel C) → TauCeti.AbsoluteGaloisGroup ℚ)
    (hliftQ_U_mem : ∀ q', QuotientGroup.mk (liftQ q') ∈ U.toSubgroup)
    (hliftQ_quot : ∀ q',
      QuotientGroup.mk (⟨QuotientGroup.mk (liftQ q'), hliftQ_U_mem q'⟩ : U.toSubgroup) = q'.out)
    (hmem_KC : ∀ g : TauCeti.AbsoluteGaloisGroup ℚ,
      g ∈ (q0FixedField p N UC).fixingSubgroup ↔
        ∃ u : U.toSubgroup, u.1 = QuotientGroup.mk g ∧
          (QuotientGroup.mk u : U.toSubgroup ⧸ V.toSubgroup) ∈ C)
    (hq_fix : Quotient.mk'' (q.out * QuotientGroup.mk (q0RealConj p N U v hv)) = q)
    (w : InfinitePlace (q0FixedField p N UC))
    (hw : w = InfinitePlace.mk (((q0RealPlaceLift p N U v).comp (liftQ q)⁻¹.toRingHom).comp
      (q0FixedField p N UC).val.toRingHom))
    (hwr : w.IsReal) :
    finrank (ZMod p) (@fixedSubspaceOfSMul p _ C B _ _ _ (repDistribMulAction B.ρ)
        (TauCeti.Rep.rightCosetFactor (S := C)
          (q.out * QuotientGroup.mk (q0RealConj p N U v hv)))) =
      finrank (ZMod p) (q0RealPlaceFixedSubspace p N UC w hwr (QuotInflMod B_UC)) := by
  let KC := q0FixedField p N UC
  let ιv := q0RealPlaceLift p N U v
  let cv : U.toSubgroup ⧸ V.toSubgroup := QuotientGroup.mk (q0RealConj p N U v hv)
  let ιq : SeparableClosure ℚ →+* ℂ := ιv.comp (liftQ q)⁻¹.toRingHom
  let embq : KC →+* ℂ := ιq.comp KC.val.toRingHom
  let ιw := q0RealPlaceLift p N UC w
  have hagree : ∀ x : KC, ιq x.1 = ιw x.1 := by
    let φw : KC →+* ℂ := ιw.comp KC.val.toRingHom
    have hφw : φw = w.embedding := RingHom.ext (q0RealPlaceLift_apply p N UC w)
    have hmk : InfinitePlace.mk embq = InfinitePlace.mk φw := by
      rw [hφw, InfinitePlace.mk_embedding, ← hw]
    have hreal_w : ComplexEmbedding.conjugate φw = φw := by
      rw [hφw]
      exact ComplexEmbedding.isReal_iff.mp (InfinitePlace.isReal_iff.mp hwr)
    rcases InfinitePlace.mk_eq_iff.mp hmk with heq | hconj
    · exact fun x ↦ RingHom.congr_fun heq x
    · exact fun x ↦ (starRingEnd ℂ).injective <|
        (RingHom.congr_fun hconj x).trans (RingHom.congr_fun hreal_w x).symm
  let τ := (exists_sepClosure_aut_of_embeddings ιw ιq).choose
  have hτ := (exists_sepClosure_aut_of_embeddings ιw ιq).choose_spec
  have hτ_UC : QuotientGroup.mk τ ∈ UC.toSubgroup := by
    change τ ∈ (q0LiftOpenSubgroup p N UC).toSubgroup
    rw [← fixingSubgroup_q0FixedField p N UC, IntermediateField.mem_fixingSubgroup_iff]
    intro x hx
    apply ιw.injective
    exact (hτ x).trans (hagree ⟨x, hx⟩)
  have hconj_q : sepComplexConj ιq = liftQ q * sepComplexConj ιv * (liftQ q)⁻¹ :=
    AlgEquiv.ext fun x ↦ ιq.injective <| by
      rw [sepComplexConj_apply]
      change star (ιv ((liftQ q)⁻¹ x)) =
        ιv (((liftQ q)⁻¹ * liftQ q) (sepComplexConj ιv ((liftQ q)⁻¹ x)))
      rw [inv_mul_cancel, AlgEquiv.one_apply, sepComplexConj_apply]
  have hgq_UC : QuotientGroup.mk (sepComplexConj ιq) ∈ UC.toSubgroup := by
    change sepComplexConj ιq ∈ (q0LiftOpenSubgroup p N UC).toSubgroup
    rw [← fixingSubgroup_q0FixedField p N UC, IntermediateField.mem_fixingSubgroup_iff]
    intro x hx
    apply ιq.injective
    rw [sepComplexConj_apply, hagree ⟨x, hx⟩, q0RealPlaceLift_apply p N UC w ⟨x, hx⟩]
    have hreal := ComplexEmbedding.isReal_iff.mp (InfinitePlace.isReal_iff.mp hwr)
    exact RingHom.congr_fun hreal ⟨x, hx⟩
  let uq : UC.toSubgroup := ⟨QuotientGroup.mk (sepComplexConj ιq), hgq_UC⟩
  let t : UC.toSubgroup := ⟨QuotientGroup.mk τ, hτ_UC⟩
  have hisconj : IsConj uq (q0RealConj p N UC w hwr) := by
    refine ⟨Units.mkOfMulEqOne t t⁻¹ (mul_inv_cancel t), Subtype.ext ?_⟩
    change QuotientGroup.mk τ * QuotientGroup.mk (sepComplexConj ιq) =
      (q0RealConj p N UC w hwr).1 * QuotientGroup.mk τ
    rw [q0RealConj_val, ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul]
    refine congrArg QuotientGroup.mk (AlgEquiv.ext fun x ↦ ιw.injective ?_)
    change ιw (τ (sepComplexConj ιq x)) = ιw (sepComplexConj ιw (τ x))
    rw [hτ, sepComplexConj_apply, sepComplexConj_apply, hτ]
  have hdim_conj := finrank_fixedSubspaceOfSMul_eq_of_isConj (p := p)
    (M := QuotInflMod B_UC) hisconj
  have hsub_eq : q0RealPlaceFixedSubspace p N UC w hwr (QuotInflMod B_UC) =
      fixedSubspaceOfSMul (p := p) (M := QuotInflMod B_UC) (q0RealConj p N UC w hwr) := by
    ext x
    exact (mem_q0RealPlaceFixedSubspace_iff p N UC w hwr (QuotInflMod B_UC) x).trans
      (mem_fixedSubspaceOfSMul_iff _ x).symm
  have huq_val : eQ (QuotientGroup.mk uq) = TauCeti.Rep.rightCosetFactor (S := C) (q.out * cv) := by
    apply Subtype.ext
    let uqU : U.toSubgroup := ⟨QuotientGroup.mk (liftQ q), hliftQ_U_mem q⟩ *
        q0RealConj p N U v hv * ⟨QuotientGroup.mk (liftQ q), hliftQ_U_mem q⟩⁻¹
    have huqU_eq : uqU.1 = uq.1 := by
      change QuotientGroup.mk (liftQ q) * (q0RealConj p N U v hv).1 *
        (QuotientGroup.mk (liftQ q))⁻¹ = QuotientGroup.mk (sepComplexConj ιq)
      rw [q0RealConj_val, hconj_q, QuotientGroup.mk_mul, QuotientGroup.mk_mul,
        QuotientGroup.mk_inv]
    have huqU_C : QuotientGroup.mk uqU ∈ C := by
      have hmem := (hmem_KC (sepComplexConj ιq)).mp
        (by rw [fixingSubgroup_q0FixedField]; exact hgq_UC)
      obtain ⟨u', hu'_val, hu'C⟩ := hmem
      have heq : uqU = u' := Subtype.ext (huqU_eq.trans hu'_val.symm)
      rwa [heq]
    have huq_eUC : uq = eUC ⟨uqU, huqU_C⟩ :=
      Subtype.ext ((heUC_val ⟨uqU, huqU_C⟩).trans huqU_eq).symm
    rw [huq_eUC, heQ]
    change QuotientGroup.mk uqU = (TauCeti.Rep.rightCosetFactor (S := C) (q.out * cv)).1
    have hfac_eq := TauCeti.Rep.rightCosetFactor_mul_out (S := C) (q.out * cv)
    rw [hq_fix] at hfac_eq
    have hfac_val : (TauCeti.Rep.rightCosetFactor (S := C) (q.out * cv) :
        U.toSubgroup ⧸ V.toSubgroup) = q.out * cv * q.out⁻¹ := eq_mul_inv_of_mul_eq hfac_eq
    rw [hfac_val]
    dsimp only [uqU]
    rw [QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_inv, hliftQ_quot q]
  let eSub : fixedSubspaceOfSMul (p := p) (M := QuotInflMod B_UC) uq ≃ₗ[ZMod p]
      @fixedSubspaceOfSMul p _ C B _ _ _ (repDistribMulAction B.ρ)
        (TauCeti.Rep.rightCosetFactor (S := C) (q.out * cv)) :=
    { toFun := fun x ↦ ⟨eB x.1, (@mem_fixedSubspaceOfSMul_iff p _ C B _ _ _
          (repDistribMulAction B.ρ) _ (eB x.1)).mpr <|
        (congrArg (fun c : C ↦ B.ρ c (eB x.1)) huq_val.symm).trans <|
          (heB uq x.1).symm.trans (congrArg eB ((mem_fixedSubspaceOfSMul_iff uq x.1).mp x.2))⟩
      invFun := fun x ↦ ⟨eB.symm x.1, (mem_fixedSubspaceOfSMul_iff uq (eB.symm x.1)).mpr <|
        eB.injective <|
          (heB uq (eB.symm x.1)).trans <|
            (congrArg (fun c : C ↦ B.ρ c (eB (eB.symm x.1))) huq_val).trans <|
              (congrArg (fun v : B ↦ B.ρ _ v) (eB.apply_symm_apply x.1)).trans <|
                ((@mem_fixedSubspaceOfSMul_iff p _ C B _ _ _
                  (repDistribMulAction B.ρ) _ x.1).mp x.2).trans (eB.apply_symm_apply x.1).symm⟩
      map_add' := fun x y ↦ Subtype.ext (eB.map_add x.1 y.1)
      map_smul' := fun c x ↦ Subtype.ext (eB.map_smul c x.1)
      left_inv := fun x ↦ Subtype.ext (eB.symm_apply_apply x.1)
      right_inv := fun x ↦ Subtype.ext (eB.apply_symm_apply x.1) }
  exact eSub.finrank_eq.symm.trans (hdim_conj.trans
    (congrArg (fun S : Submodule (ZMod p) (QuotInflMod B_UC) ↦ finrank (ZMod p) S) hsub_eq.symm))

private theorem q0ArchFiber_real_eq (p N : ℕ) [Fact p.Prime]
    (U UC : OpenSubgroup (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N))
    (hUC_le : UC ≤ U)
    (V : OpenNormalSubgroup U.toSubgroup) (VC : OpenNormalSubgroup UC.toSubgroup)
    (C : Subgroup (U.toSubgroup ⧸ V.toSubgroup))
    (eUC : C.comap (QuotientGroup.mk' V.toSubgroup) ≃ₜ* UC.toSubgroup)
    (heUC_val : ∀ u : C.comap (QuotientGroup.mk' V.toSubgroup), (eUC u : _).1 = u.1.1)
    (eQ : UC.toSubgroup ⧸ VC.toSubgroup ≃* C)
    (heQ : ∀ u : C.comap (QuotientGroup.mk' V.toSubgroup),
      (eQ (QuotientGroup.mk (eUC u)) : U.toSubgroup ⧸ V.toSubgroup) = QuotientGroup.mk u.1)
    (B : FDRep (ZMod p) C)
    (B_UC : FDRep (ZMod p) (UC.toSubgroup ⧸ VC.toSubgroup))
    (eB : QuotInflMod B_UC ≃ₗ[ZMod p] B)
    (heB : ∀ (u : UC.toSubgroup) (x : QuotInflMod B_UC),
      eB (u • x) = B.ρ (eQ (QuotientGroup.mk u)) (eB x))
    (v : InfinitePlace (q0FixedField p N U)) (hv : v.IsReal)
    (liftQ : Quotient (QuotientGroup.rightRel C) → TauCeti.AbsoluteGaloisGroup ℚ)
    (hliftQ_U_mem : ∀ q', QuotientGroup.mk (liftQ q') ∈ U.toSubgroup)
    (hliftQ_quot : ∀ q',
      QuotientGroup.mk (⟨QuotientGroup.mk (liftQ q'), hliftQ_U_mem q'⟩ : U.toSubgroup) = q'.out)
    (hmem_KC : ∀ g : TauCeti.AbsoluteGaloisGroup ℚ,
      g ∈ (q0FixedField p N UC).fixingSubgroup ↔
        ∃ u : U.toSubgroup, u.1 = QuotientGroup.mk g ∧
          (QuotientGroup.mk u : U.toSubgroup ⧸ V.toSubgroup) ∈ C)
    (hemb_comap : ∀ q : Quotient (QuotientGroup.rightRel C),
      (InfinitePlace.mk (((q0RealPlaceLift p N U v).comp (liftQ q)⁻¹.toRingHom).comp
        (q0FixedField p N UC).val.toRingHom)).comap
        (@algebraMap (q0FixedField p N U) (q0FixedField p N UC) _ _
          (instAlgebraQ0FixedFieldOfLe p N hUC_le)) = v)
    (hemb_inj : Injective (fun q : Quotient (QuotientGroup.rightRel C) ↦
      ((q0RealPlaceLift p N U v).comp (liftQ q)⁻¹.toRingHom).comp
        (q0FixedField p N UC).val.toRingHom))
    (hemb_surj : ∀ w : InfinitePlace (q0FixedField p N UC),
      w.comap (@algebraMap (q0FixedField p N U) (q0FixedField p N UC) _ _
        (instAlgebraQ0FixedFieldOfLe p N hUC_le)) = v →
        ∃ q : Quotient (QuotientGroup.rightRel C),
          InfinitePlace.mk (((q0RealPlaceLift p N U v).comp (liftQ q)⁻¹.toRingHom).comp
            (q0FixedField p N UC).val.toRingHom) = w) :
    let _ : Algebra (q0FixedField p N U) (q0FixedField p N UC) :=
      instAlgebraQ0FixedFieldOfLe p N hUC_le
    let _ := Classical.decEq (InfinitePlace (q0FixedField p N U))
    let _ := Classical.decPred (fun w : InfinitePlace (q0FixedField p N UC) ↦ w.IsReal)
    (finrank (ZMod p) (QuotInflMod (indFDRep B)) : ℤ) -
        finrank (ZMod p) (q0RealPlaceFixedSubspace p N U v hv (QuotInflMod (indFDRep B))) =
      ∑ w ∈ Finset.univ.filter (fun w : InfinitePlace (q0FixedField p N UC) ↦
          w.comap (algebraMap (q0FixedField p N U) (q0FixedField p N UC)) = v),
        if hw : w.IsReal then
          (finrank (ZMod p) (QuotInflMod B_UC) : ℤ) -
            finrank (ZMod p) (q0RealPlaceFixedSubspace p N UC w hw (QuotInflMod B_UC))
        else (finrank (ZMod p) (QuotInflMod B_UC) : ℤ) := by
  classical
  let F := q0FixedField p N U
  let KC := q0FixedField p N UC
  let _ : Algebra F KC := instAlgebraQ0FixedFieldOfLe p N hUC_le
  let Q := Quotient (QuotientGroup.rightRel C)
  let _ : Fintype Q := Fintype.ofFinite Q
  let ιv := q0RealPlaceLift p N U v
  let emb (q : Q) : KC →+* ℂ := (ιv.comp (liftQ q)⁻¹.toRingHom).comp KC.val.toRingHom
  let cv : U.toSubgroup ⧸ V.toSubgroup := QuotientGroup.mk (q0RealConj p N U v hv)
  have hcv_sq : cv * cv = 1 := by
    change QuotientGroup.mk (q0RealConj p N U v hv) *
      QuotientGroup.mk (q0RealConj p N U v hv) = 1
    rw [← QuotientGroup.mk_mul, q0RealConj_mul_self, QuotientGroup.mk_one]
  let σ : Q → Q := fun q ↦ Quotient.mk'' (q.out * cv)
  have hσ_invol : ∀ q : Q, σ (σ q) = q := fun q ↦ by
    have h1 := TauCeti.Rep.rightCosetFactor_mul_out (S := C) (q.out * cv)
    have h2 : (TauCeti.Rep.rightCosetFactor (S := C) (q.out * cv) : _) *
        ((σ q).out * cv) = q.out := by
      rw [← mul_assoc, h1, mul_assoc, hcv_sq, mul_one]
    calc
      σ (σ q) = Quotient.mk'' ((σ q).out * cv) := rfl
      _ = Quotient.mk'' ((TauCeti.Rep.rightCosetFactor (S := C) (q.out * cv) : _) *
            ((σ q).out * cv)) := (TauCeti.Rep.rightCoset_mk_mul _ _).symm
      _ = Quotient.mk'' q.out := congrArg Quotient.mk'' h2
      _ = q := Quotient.out_eq' q
  let ιQ := Fintype.equivFin Q
  let Q_fix := Finset.univ.filter fun q : Q ↦ σ q = q
  let Q_lo := Finset.univ.filter fun q : Q ↦ ιQ q < ιQ (σ q)
  have hconj_emb : ∀ q : Q, ComplexEmbedding.conjugate (emb q) = emb (σ q) := fun q ↦ by
    refine RingHom.ext fun x ↦ ?_
    change star (ιv ((liftQ q)⁻¹ x.1)) = ιv ((liftQ (σ q))⁻¹ x.1)
    rw [← sepComplexConj_apply]
    apply congrArg ιv
    have hmem : liftQ (σ q) * (sepComplexConj ιv * (liftQ q)⁻¹) ∈ KC.fixingSubgroup := by
      refine (hmem_KC _).mpr ⟨⟨QuotientGroup.mk (liftQ (σ q)), hliftQ_U_mem (σ q)⟩ *
          (q0RealConj p N U v hv * ⟨QuotientGroup.mk (liftQ q), hliftQ_U_mem q⟩⁻¹), by
        rw [Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv, q0RealConj_val,
          QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_inv], ?_⟩
      rw [QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_inv,
        hliftQ_quot (σ q), hliftQ_quot q]
      have hrel := Quotient.eq''.mp (Quotient.out_eq' (σ q))
      rw [QuotientGroup.rightRel_apply] at hrel
      have hinv := C.inv_mem hrel
      have hc_inv : cv⁻¹ = cv := inv_eq_of_mul_eq_one_right hcv_sq
      have heq : (σ q).out * (cv * q.out⁻¹) = (q.out * cv * (σ q).out⁻¹)⁻¹ := by
        rw [mul_inv_rev, mul_inv_rev, inv_inv, hc_inv]
      rwa [heq]
    have hfix : liftQ (σ q) (sepComplexConj ιv ((liftQ q)⁻¹ x.1)) = x.1 := hmem x
    calc
      sepComplexConj ιv ((liftQ q)⁻¹ x.1)
          = (liftQ (σ q))⁻¹ (liftQ (σ q) (sepComplexConj ιv ((liftQ q)⁻¹ x.1))) :=
            ((liftQ (σ q)).symm_apply_apply _).symm
      _ = (liftQ (σ q))⁻¹ x.1 := congrArg ((liftQ (σ q))⁻¹ : TauCeti.AbsoluteGaloisGroup ℚ) hfix
  have hemb_mk_eq : ∀ q₁ q₂ : Q,
      InfinitePlace.mk (emb q₁) = InfinitePlace.mk (emb q₂) ↔ q₁ = q₂ ∨ q₁ = σ q₂ :=
    fun q₁ q₂ ↦ by
      rw [InfinitePlace.mk_eq_iff, hconj_emb q₁]
      refine ⟨fun h ↦ h.imp (fun h1 ↦ hemb_inj h1) (fun h2 ↦ ?_),
        fun h ↦ h.imp (fun h1 ↦ congrArg emb h1) (fun h2 ↦ ?_)⟩
      · have h3 := congrArg σ (hemb_inj h2)
        rwa [hσ_invol] at h3
      · rw [h2, hσ_invol]
  have hreal_iff : ∀ q : Q, (InfinitePlace.mk (emb q)).IsReal ↔ q ∈ Q_fix := fun q ↦ by
    rw [InfinitePlace.isReal_mk_iff, ComplexEmbedding.isReal_iff, hconj_emb q]
    simp only [Q_fix, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h ↦ hemb_inj h, fun h ↦ congrArg emb h⟩
  let fib := Finset.univ.filter fun w : InfinitePlace KC ↦ w.comap (algebraMap F KC) = v
  let fibR := fib.filter InfinitePlace.IsReal
  let fibC := fib.filter (fun w ↦ ¬ w.IsReal)
  have hfib_split : ∑ w ∈ fib, (if hw : w.IsReal then
        (finrank (ZMod p) (QuotInflMod B_UC) : ℤ) -
          finrank (ZMod p) (q0RealPlaceFixedSubspace p N UC w hw (QuotInflMod B_UC))
      else (finrank (ZMod p) (QuotInflMod B_UC) : ℤ)) =
    (∑ w ∈ fibR, if hw : w.IsReal then (finrank (ZMod p) (QuotInflMod B_UC) : ℤ) -
        finrank (ZMod p) (q0RealPlaceFixedSubspace p N UC w hw (QuotInflMod B_UC)) else 0) +
    (fibC.card : ℤ) * (finrank (ZMod p) (QuotInflMod B_UC) : ℤ) := by
    rw [← Finset.sum_filter_add_sum_filter_not fib InfinitePlace.IsReal]
    congr 1
    · refine Finset.sum_congr rfl fun w hw ↦ ?_
      have hwr : w.IsReal := (Finset.mem_filter.mp hw).2
      rw [dite_eq_left hwr, dite_eq_left hwr]
    · rw [Finset.sum_congr rfl (fun w hw ↦ dite_eq_right (Finset.mem_filter.mp hw).2),
        Finset.sum_const, nsmul_eq_mul]
  have hdimB : finrank (ZMod p) (QuotInflMod B_UC) = finrank (ZMod p) B := eB.finrank_eq
  have hsum_R : (∑ q ∈ Q_fix, ((finrank (ZMod p) B : ℤ) -
        finrank (ZMod p) (@fixedSubspaceOfSMul p _ C B _ _ _ (repDistribMulAction B.ρ)
          (TauCeti.Rep.rightCosetFactor (S := C) (q.out * cv))))) =
      ∑ w ∈ fibR, if hw : w.IsReal then (finrank (ZMod p) (QuotInflMod B_UC) : ℤ) -
        finrank (ZMod p) (q0RealPlaceFixedSubspace p N UC w hw (QuotInflMod B_UC)) else 0 := by
    refine Finset.sum_bij (fun q _ ↦ InfinitePlace.mk (emb q)) ?_ ?_ ?_ ?_
    · intro q hq
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hemb_comap q⟩,
        (hreal_iff q).mpr hq⟩
    · intro q₁ _ q₂ h₂ heq
      rcases (hemb_mk_eq q₁ q₂).mp heq with rfl | hσ
      · rfl
      · rw [(Finset.mem_filter.mp h₂).2] at hσ
        exact hσ
    · intro w hw
      obtain ⟨q, rfl⟩ := hemb_surj w (Finset.mem_filter.mp (Finset.mem_filter.mp hw).1).2
      exact ⟨q, (hreal_iff q).mp (Finset.mem_filter.mp hw).2, rfl⟩
    · intro q hq
      have hwr : (InfinitePlace.mk (emb q)).IsReal := (hreal_iff q).mpr hq
      have hterm := q0ArchFiber_real_dim_eq p N U UC V VC C eUC heUC_val eQ heQ B B_UC eB heB
        v hv q liftQ hliftQ_U_mem hliftQ_quot hmem_KC (Finset.mem_filter.mp hq).2
        (InfinitePlace.mk (emb q)) rfl hwr
      split_ifs
      exact congrArg₂ (fun a b : ℕ ↦ (a : ℤ) - (b : ℤ)) hdimB.symm hterm
  have hcard_C : Q_lo.card = fibC.card := by
    refine Finset.card_bij (fun q _ ↦ InfinitePlace.mk (emb q)) ?_ ?_ ?_
    · intro q hq
      have hnf : q ∉ Q_fix := fun hf ↦ by
        have h1 := (Finset.mem_filter.mp hf).2
        have h2 := (Finset.mem_filter.mp hq).2
        rw [h1] at h2
        exact lt_irrefl _ h2
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hemb_comap q⟩,
        fun hr ↦ hnf ((hreal_iff q).mp hr)⟩
    · intro q₁ h₁ q₂ h₂ heq
      rcases (hemb_mk_eq q₁ q₂).mp heq with rfl | hσ
      · rfl
      · exfalso
        have hlt1 := (Finset.mem_filter.mp h₁).2
        have hlt2 := (Finset.mem_filter.mp h₂).2
        rw [hσ, hσ_invol q₂] at hlt1
        exact lt_asymm hlt1 hlt2
    · intro w hw
      obtain ⟨q, rfl⟩ := hemb_surj w (Finset.mem_filter.mp (Finset.mem_filter.mp hw).1).2
      have hnr : ¬ (InfinitePlace.mk (emb q)).IsReal := (Finset.mem_filter.mp hw).2
      have hnf : σ q ≠ q := fun h ↦ hnr ((hreal_iff q).mpr
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
      rcases lt_trichotomy (ιQ q) (ιQ (σ q)) with hlt | heq | hgt
      · exact ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, rfl⟩
      · exact absurd (ιQ.injective heq).symm hnf
      · refine ⟨σ q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rwa [hσ_invol q]⟩, ?_⟩
        exact (hemb_mk_eq (σ q) q).mpr (Or.inr rfl)
  let eFix : q0RealPlaceFixedSubspace p N U v hv (QuotInflMod (indFDRep B)) ≃ₗ[ZMod p]
      @fixedSubspaceOfSMul p _ (U.toSubgroup ⧸ V.toSubgroup) (indFDRep B) _ _ _
        (repDistribMulAction (indFDRep B).ρ) cv :=
    { toFun := fun x ↦ ⟨x.1, (@mem_fixedSubspaceOfSMul_iff p _ (U.toSubgroup ⧸ V.toSubgroup)
          (indFDRep B) _ _ _ (repDistribMulAction (indFDRep B).ρ) cv x.1).mpr
        ((mem_q0RealPlaceFixedSubspace_iff p N U v hv (QuotInflMod (indFDRep B)) x.1).mp x.2)⟩
      invFun := fun x ↦ ⟨x.1, (mem_q0RealPlaceFixedSubspace_iff p N U v hv
          (QuotInflMod (indFDRep B)) x.1).mpr
        ((@mem_fixedSubspaceOfSMul_iff p _ (U.toSubgroup ⧸ V.toSubgroup)
          (indFDRep B) _ _ _ (repDistribMulAction (indFDRep B).ρ) cv x.1).mp x.2)⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hlhs : (finrank (ZMod p) (QuotInflMod (indFDRep B)) : ℤ) -
        finrank (ZMod p) (q0RealPlaceFixedSubspace p N U v hv (QuotInflMod (indFDRep B))) =
      (finrank (ZMod p) (indFDRep B) : ℤ) -
        finrank (ZMod p) (@fixedSubspaceOfSMul p _ (U.toSubgroup ⧸ V.toSubgroup) (indFDRep B)
          _ _ _ (repDistribMulAction (indFDRep B).ρ) cv) :=
    congrArg₂ (fun a b : ℕ ↦ (a : ℤ) - (b : ℤ))
      (quotInflModLinearEquiv (indFDRep B)).finrank_eq eFix.finrank_eq
  have _ : CompactSpace U.toSubgroup := compactSpace_openSubgroup U
  have _ : Finite (U.toSubgroup ⧸ V.toSubgroup) :=
    V.toSubgroup.quotient_finite_of_isOpen V.isOpen
  have hmain := finrank_indFDRep_sub_fixed_eq C B cv hcv_sq
  have hmain' : (finrank (ZMod p) (indFDRep B) : ℤ) -
        finrank (ZMod p) (@fixedSubspaceOfSMul p _ (U.toSubgroup ⧸ V.toSubgroup) (indFDRep B)
          _ _ _ (repDistribMulAction (indFDRep B).ρ) cv) =
      (∑ q ∈ Q_fix, ((finrank (ZMod p) B : ℤ) -
        finrank (ZMod p) (@fixedSubspaceOfSMul p _ C B _ _ _ (repDistribMulAction B.ρ)
          (TauCeti.Rep.rightCosetFactor (S := C) (q.out * cv))))) +
      (Q_lo.card : ℤ) * (finrank (ZMod p) B : ℤ) := by
    refine hmain.trans (congrArg₂ (· + ·) ?_ ?_)
    · exact Finset.sum_congr (Finset.ext fun q ↦ by
        simp only [Q_fix, Finset.mem_filter, Finset.mem_univ, true_and]; rfl) (fun _ _ ↦ rfl)
    · exact congrArg (· * (finrank (ZMod p) B : ℤ)) (congrArg Nat.cast (congrArg Finset.card
        (Finset.ext fun q ↦ by
          simp only [Q_lo, Finset.mem_filter, Finset.mem_univ, true_and]; rfl)))
  dsimp only
  refine hlhs.trans (hmain'.trans (Eq.symm ?_))
  refine Eq.trans ?_ (hfib_split.trans (congrArg₂ (· + ·) hsum_R.symm
    (congrArg₂ (· * ·) (congrArg Nat.cast hcard_C.symm) (congrArg Nat.cast hdimB))))
  exact Finset.sum_congr (Finset.ext fun w ↦ by
      simp only [fib, Finset.mem_filter, Finset.mem_univ, true_and]; rfl)
    (fun w _ ↦ by split_ifs <;> rfl)

private theorem archimedeanEulerSum_indFDRep_eq (p N : ℕ) [Fact p.Prime]
    (U : OpenSubgroup (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N))
    (V : OpenNormalSubgroup U.toSubgroup) (C : Subgroup (U.toSubgroup ⧸ V.toSubgroup))
    (B : FDRep (ZMod p) C)
    (B_UC : FDRep (ZMod p)
      ((q0ComapOpenSubgroup p N U V C).toSubgroup ⧸
        (q0ComapNormalSubgroup p N U V C).toSubgroup))
    (eB : QuotInflMod B_UC ≃ₗ[ZMod p] B)
    (heB : ∀ (u : (q0ComapOpenSubgroup p N U V C).toSubgroup) (x : QuotInflMod B_UC),
      eB (u • x) = B.ρ (q0ComapQuotEquiv p N U V C (QuotientGroup.mk u)) (eB x)) :
    archimedeanEulerSum p N U (QuotInflMod (indFDRep B)) =
      archimedeanEulerSum p N (q0ComapOpenSubgroup p N U V C) (QuotInflMod B_UC) := by
  classical
  let UC := q0ComapOpenSubgroup p N U V C
  let VC := q0ComapNormalSubgroup p N U V C
  let eQ := q0ComapQuotEquiv p N U V C
  let F := q0FixedField p N U
  let KC := q0FixedField p N UC
  let _ : Algebra F KC := instAlgebraQ0FixedFieldOfLe p N (q0ComapOpenSubgroup_le p N U V C)
  let Q := Quotient (QuotientGroup.rightRel C)
  let _ : Fintype Q := Fintype.ofFinite Q
  let liftQ : Q → TauCeti.AbsoluteGaloisGroup ℚ := fun q ↦
    (QuotientGroup.mk_surjective (Quotient.out q.out : U.toSubgroup).1).choose
  have hliftQ_mk : ∀ q : Q,
      QuotientGroup.mk (liftQ q) = (Quotient.out q.out : U.toSubgroup).1 :=
    fun q ↦ (QuotientGroup.mk_surjective _).choose_spec
  have hliftQ_U_mem : ∀ q : Q, QuotientGroup.mk (liftQ q) ∈ U.toSubgroup := fun q ↦ by
    rw [hliftQ_mk]
    exact (Quotient.out q.out : U.toSubgroup).2
  have hliftQ_U : ∀ q : Q, liftQ q ∈ F.fixingSubgroup := fun q ↦ by
    rw [fixingSubgroup_q0FixedField]
    exact hliftQ_U_mem q
  have hliftQ_quot : ∀ q : Q,
      QuotientGroup.mk (⟨QuotientGroup.mk (liftQ q), hliftQ_U_mem q⟩ : U.toSubgroup) =
        q.out := fun q ↦ by
    have heq : (⟨QuotientGroup.mk (liftQ q), hliftQ_U_mem q⟩ : U.toSubgroup) =
        Quotient.out q.out := Subtype.ext (hliftQ_mk q)
    rw [heq, QuotientGroup.out_eq']
  have hmem_KC : ∀ g : TauCeti.AbsoluteGaloisGroup ℚ,
      g ∈ KC.fixingSubgroup ↔ ∃ u : U.toSubgroup, u.1 = QuotientGroup.mk g ∧
        (QuotientGroup.mk u : U.toSubgroup ⧸ V.toSubgroup) ∈ C := fun g ↦ by
    rw [fixingSubgroup_q0FixedField]
    change QuotientGroup.mk g ∈ (q0ComapOpenSubgroup p N U V C).toSubgroup ↔ _
    dsimp only [q0ComapOpenSubgroup]
    rw [mem_openSubgroupMap_iff]
    constructor
    · rintro ⟨u, huC, hug⟩
      exact ⟨u, hug, huC⟩
    · rintro ⟨u, hug, huC⟩
      exact ⟨u, huC, hug⟩
  refine (archimedeanEulerSum_eq p N U (QuotInflMod (indFDRep B))).trans
    (Eq.trans ?_ (archimedeanEulerSum_eq p N UC (QuotInflMod B_UC)).symm)
  rw [← Finset.sum_fiberwise_of_maps_to
    (g := fun w : InfinitePlace KC ↦ w.comap (algebraMap F KC))
    (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  let ιv := q0RealPlaceLift p N U v
  let emb (q : Q) : KC →+* ℂ := (ιv.comp (liftQ q)⁻¹.toRingHom).comp KC.val.toRingHom
  have hemb_comap : ∀ q : Q, (InfinitePlace.mk (emb q)).comap (algebraMap F KC) = v := fun q ↦ by
    rw [InfinitePlace.comap_mk]
    have hres : (emb q).comp (algebraMap F KC) = v.embedding := RingHom.ext fun a ↦ by
      change ιv ((liftQ q)⁻¹ (algebraMap F KC a).1) = v.embedding a
      have hval : (algebraMap F KC a).1 = a.1 :=
        instAlgebraQ0FixedFieldOfLe_algebraMap_val p N (q0ComapOpenSubgroup_le p N U V C) a
      have hfix : (liftQ q)⁻¹ a.1 = a.1 :=
        (IntermediateField.mem_fixingSubgroup_iff F (liftQ q)⁻¹).mp
          (Subgroup.inv_mem _ (hliftQ_U q)) a.1 a.2
      rw [hval, hfix, q0RealPlaceLift_apply]
    rw [hres, InfinitePlace.mk_embedding]
  have hemb_inj : Injective emb := fun q₁ q₂ h ↦ by
    have h1 : (liftQ q₂) * (liftQ q₁)⁻¹ ∈ KC.fixingSubgroup := by
      intro x
      apply ιv.injective
      have hx := RingHom.congr_fun h x
      change ιv ((liftQ q₁)⁻¹ x.1) = ιv ((liftQ q₂)⁻¹ x.1) at hx
      have h2 : (liftQ q₁)⁻¹ x.1 = (liftQ q₂)⁻¹ x.1 := ιv.injective hx
      change ιv (liftQ q₂ ((liftQ q₁)⁻¹ x.1)) = ιv x.1
      rw [h2]
      exact congrArg ιv ((liftQ q₂).apply_symm_apply x.1)
    obtain ⟨u, hu_val, huC⟩ := (hmem_KC _).mp h1
    have hq_rel : QuotientGroup.rightRel C q₂.out q₁.out := by
      rw [QuotientGroup.rightRel_apply]
      have hu_eq : QuotientGroup.mk u = q₂.out * q₁.out⁻¹ := by
        have hu_sub : u = ⟨QuotientGroup.mk (liftQ q₂), hliftQ_U_mem q₂⟩ *
            (⟨QuotientGroup.mk (liftQ q₁), hliftQ_U_mem q₁⟩ : U.toSubgroup)⁻¹ :=
          Subtype.ext <| by
            rw [hu_val, QuotientGroup.mk_mul, QuotientGroup.mk_inv]
            rfl
        calc
          (QuotientGroup.mk u : U.toSubgroup ⧸ V.toSubgroup)
              = QuotientGroup.mk (⟨QuotientGroup.mk (liftQ q₂), hliftQ_U_mem q₂⟩ *
                  (⟨QuotientGroup.mk (liftQ q₁), hliftQ_U_mem q₁⟩ : U.toSubgroup)⁻¹) :=
                congrArg (QuotientGroup.mk : U.toSubgroup → U.toSubgroup ⧸ V.toSubgroup) hu_sub
          _ = QuotientGroup.mk (⟨QuotientGroup.mk (liftQ q₂), hliftQ_U_mem q₂⟩ : U.toSubgroup) *
                (QuotientGroup.mk
                  (⟨QuotientGroup.mk (liftQ q₁), hliftQ_U_mem q₁⟩ : U.toSubgroup))⁻¹ := by
                rw [QuotientGroup.mk_mul, QuotientGroup.mk_inv]
          _ = q₂.out * q₁.out⁻¹ := congrArg₂ (· * ·⁻¹) (hliftQ_quot q₂) (hliftQ_quot q₁)
      have hinv : q₁.out * q₂.out⁻¹ = (QuotientGroup.mk u)⁻¹ := by
        rw [hu_eq, mul_inv_rev, inv_inv]
      rw [hinv]
      exact C.inv_mem huC
    exact (Quotient.out_eq' q₁).symm.trans
      ((Quotient.eq''.mpr hq_rel).symm.trans (Quotient.out_eq' q₂))
  have hemb_surj : ∀ w : InfinitePlace KC, w.comap (algebraMap F KC) = v →
      ∃ q : Q, InfinitePlace.mk (emb q) = w := fun w hw ↦ by
    obtain ⟨ιw, hιw⟩ := exists_sepClosure_embedding_extends w.embedding
    let φw : F →+* ℂ := ιw.comp F.val.toRingHom
    let φv : F →+* ℂ := ιv.comp F.val.toRingHom
    have hmk_F : InfinitePlace.mk φw = InfinitePlace.mk φv := by
      have h1 : φw = w.embedding.comp (algebraMap F KC) :=
        RingHom.ext fun a ↦ by
          have hval := instAlgebraQ0FixedFieldOfLe_algebraMap_val p N
            (q0ComapOpenSubgroup_le p N U V C) a
          exact (congrArg ιw hval.symm).trans (hιw (algebraMap F KC a))
      have h2 : φv = v.embedding :=
        RingHom.ext fun a ↦ q0RealPlaceLift_apply p N U v a
      rw [h1, h2, ← InfinitePlace.comap_mk, InfinitePlace.mk_embedding,
        InfinitePlace.mk_embedding]
      exact hw
    let ιw' : SeparableClosure ℚ →+* ℂ :=
      if φw = φv then ιw else (starRingEnd ℂ).comp ιw
    have hιw'_F : ∀ a : F, ιw' a.1 = ιv a.1 := fun a ↦ by
      dsimp only [ιw']
      split_ifs with h
      · exact RingHom.congr_fun h a
      · rcases InfinitePlace.mk_eq_iff.mp hmk_F with heq | hconj
        · exact absurd heq h
        · exact RingHom.congr_fun hconj a
    have hιw'_mk : InfinitePlace.mk (ιw'.comp KC.val.toRingHom) = w := by
      dsimp only [ιw']
      split_ifs
      · rw [show ιw.comp KC.val.toRingHom = w.embedding from RingHom.ext hιw,
          InfinitePlace.mk_embedding]
      · rw [show ((starRingEnd ℂ).comp ιw).comp KC.val.toRingHom =
            ComplexEmbedding.conjugate w.embedding from RingHom.ext fun x ↦
              congrArg (starRingEnd ℂ) (hιw x),
          InfinitePlace.mk_conjugate_eq, InfinitePlace.mk_embedding]
    obtain ⟨τ, hτ⟩ := exists_sepClosure_aut_of_embeddings ιv ιw'
    have hτ_U : QuotientGroup.mk τ ∈ U.toSubgroup := by
      change τ ∈ (q0LiftOpenSubgroup p N U).toSubgroup
      rw [← fixingSubgroup_q0FixedField p N U, IntermediateField.mem_fixingSubgroup_iff]
      intro a ha
      apply ιv.injective
      exact (hτ a).trans (hιw'_F ⟨a, ha⟩)
    let uτ : U.toSubgroup := ⟨QuotientGroup.mk τ, hτ_U⟩
    let q : Q := Quotient.mk'' (QuotientGroup.mk uτ⁻¹ : U.toSubgroup ⧸ V.toSubgroup)
    refine ⟨q, ?_⟩
    rw [← hιw'_mk]
    congr 1
    refine RingHom.ext fun x ↦ ?_
    change ιv ((liftQ q)⁻¹ x.1) = ιw' x.1
    rw [← hτ x.1]
    apply congrArg ιv
    have hmem : liftQ q * τ ∈ KC.fixingSubgroup := by
      refine (hmem_KC _).mpr ⟨⟨QuotientGroup.mk (liftQ q), hliftQ_U_mem q⟩ * uτ, by
          rw [Subgroup.coe_mul, QuotientGroup.mk_mul], ?_⟩
      rw [QuotientGroup.mk_mul, hliftQ_quot q]
      have hrel := Quotient.eq''.mp (Quotient.out_eq' q)
      rw [QuotientGroup.rightRel_apply] at hrel
      have hrel' : (QuotientGroup.mk uτ)⁻¹ * q.out⁻¹ ∈ C := by
        simpa only [QuotientGroup.mk_inv] using hrel
      have hinv := C.inv_mem hrel'
      rwa [mul_inv_rev, inv_inv, inv_inv] at hinv
    have hfix : liftQ q (τ x.1) = x.1 := hmem x
    calc
      (liftQ q)⁻¹ x.1 = (liftQ q)⁻¹ (liftQ q (τ x.1)) :=
        congrArg ((liftQ q)⁻¹ : TauCeti.AbsoluteGaloisGroup ℚ) hfix.symm
      _ = τ x.1 := (liftQ q).symm_apply_apply (τ x.1)
  by_cases hv : v.IsReal
  · rw [dite_eq_left hv]
    have heUC_val : ∀ u : C.comap (QuotientGroup.mk' V.toSubgroup),
        (q0ComapOpenSubgroupEquiv p N U V C u : _).1 = u.1.1 := fun u ↦
      openSubgroupMapEquiv_apply_val U
        ⟨C.comap (QuotientGroup.mk' V.toSubgroup),
          (isOpen_discrete (C : Set (U.toSubgroup ⧸ V.toSubgroup))).preimage
            QuotientGroup.continuous_mk⟩ u
    exact q0ArchFiber_real_eq p N U UC (q0ComapOpenSubgroup_le p N U V C) V VC C
      (q0ComapOpenSubgroupEquiv p N U V C) heUC_val eQ (q0ComapQuotEquiv_mk p N U V C) B B_UC
      eB heB v hv liftQ hliftQ_U_mem hliftQ_quot hmem_KC hemb_comap hemb_inj hemb_surj
  · rw [dite_eq_right hv]
    let fib := Finset.univ.filter fun w : InfinitePlace KC ↦ w.comap (algebraMap F KC) = v
    have hfib_cx : ∀ w ∈ fib, ¬ w.IsReal := fun w hw hr ↦ by
      have hv_real : v.IsReal := by
        rw [← (Finset.mem_filter.mp hw).2, ← InfinitePlace.mk_embedding w, InfinitePlace.comap_mk]
        exact InfinitePlace.isReal_mk_iff.mpr (ComplexEmbedding.isReal_iff.mpr
          (RingHom.ext fun a ↦ RingHom.congr_fun
            (ComplexEmbedding.isReal_iff.mp (InfinitePlace.isReal_iff.mp hr)) (algebraMap F KC a)))
      exact hv hv_real
    have hcard_fib : fib.card = Fintype.card Q := by
      symm
      refine Finset.card_bij (fun q _ ↦ InfinitePlace.mk (emb q)) ?_ ?_ ?_
      · intro q _
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hemb_comap q⟩
      · intro q₁ _ q₂ _ heq
        rcases InfinitePlace.mk_eq_iff.mp heq with h1 | h2
        · exact hemb_inj h1
        · exfalso
          have hconj_v : ComplexEmbedding.conjugate v.embedding = v.embedding := by
            refine RingHom.ext fun a ↦ ?_
            have hval := instAlgebraQ0FixedFieldOfLe_algebraMap_val p N
              (q0ComapOpenSubgroup_le p N U V C) a
            have h3 := RingHom.congr_fun h2 (algebraMap F KC a)
            change star (ιv ((liftQ q₁)⁻¹ (algebraMap F KC a).1)) =
              ιv ((liftQ q₂)⁻¹ (algebraMap F KC a).1) at h3
            have hfix1 : (liftQ q₁)⁻¹ a.1 = a.1 :=
              (IntermediateField.mem_fixingSubgroup_iff F (liftQ q₁)⁻¹).mp
                (Subgroup.inv_mem _ (hliftQ_U q₁)) a.1 a.2
            have hfix2 : (liftQ q₂)⁻¹ a.1 = a.1 :=
              (IntermediateField.mem_fixingSubgroup_iff F (liftQ q₂)⁻¹).mp
                (Subgroup.inv_mem _ (hliftQ_U q₂)) a.1 a.2
            rw [hval, hfix1, hfix2, q0RealPlaceLift_apply] at h3
            exact h3
          exact hv (InfinitePlace.isReal_iff.mpr (ComplexEmbedding.isReal_iff.mpr hconj_v))
      · intro w hw
        obtain ⟨q, rfl⟩ := hemb_surj w (Finset.mem_filter.mp hw).2
        exact ⟨q, Finset.mem_univ _, rfl⟩
    have hsum_cx : ∑ w ∈ Finset.univ.filter
            (fun w : InfinitePlace KC ↦ w.comap (algebraMap F KC) = v),
          (if hw : w.IsReal then (finrank (ZMod p) (QuotInflMod B_UC) : ℤ) -
            finrank (ZMod p) (q0RealPlaceFixedSubspace p N UC w hw (QuotInflMod B_UC))
          else (finrank (ZMod p) (QuotInflMod B_UC) : ℤ)) =
        (Fintype.card Q : ℤ) * (finrank (ZMod p) (QuotInflMod B_UC) : ℤ) := by
      have h1 : ∀ w ∈ Finset.univ.filter
            (fun w : InfinitePlace KC ↦ w.comap (algebraMap F KC) = v),
          (if hw : w.IsReal then (finrank (ZMod p) (QuotInflMod B_UC) : ℤ) -
            finrank (ZMod p) (q0RealPlaceFixedSubspace p N UC w hw (QuotInflMod B_UC))
          else (finrank (ZMod p) (QuotInflMod B_UC) : ℤ)) =
            (finrank (ZMod p) (QuotInflMod B_UC) : ℤ) := fun w hw ↦
        dite_eq_right (hfib_cx w (Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, (Finset.mem_filter.mp hw).2⟩))
      rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul]
      have hcard_eq : (Finset.univ.filter (fun w : InfinitePlace KC ↦
          w.comap (algebraMap F KC) = v)).card = fib.card :=
        congrArg Finset.card (Finset.ext fun w ↦ by
          simp only [fib, Finset.mem_filter, Finset.mem_univ, true_and])
      rw [hcard_eq, hcard_fib]
    have hdimInd : finrank (ZMod p) (indFDRep B) = Fintype.card Q * finrank (ZMod p) B := by
      have _ : CompactSpace U.toSubgroup := compactSpace_openSubgroup U
      have _ : Finite (U.toSubgroup ⧸ V.toSubgroup) :=
        V.toSubgroup.quotient_finite_of_isOpen V.isOpen
      exact (finrank_indFDRep_eq C B).trans
        (congrArg (· * finrank (ZMod p) B) Nat.card_eq_fintype_card)
    have hnat : finrank (ZMod p) (QuotInflMod (indFDRep B)) =
        Fintype.card Q * finrank (ZMod p) (QuotInflMod B_UC) :=
      ((quotInflModLinearEquiv (indFDRep B)).finrank_eq).trans
        (hdimInd.trans (congrArg (Fintype.card Q * ·) eB.finrank_eq.symm))
    exact ((congrArg (Nat.cast : ℕ → ℤ) hnat).trans (Nat.cast_mul _ _)).trans hsum_cx.symm

/-- Unconditional Shapiro + archimedean Mackey + coprime Euler evaluation for an induced
representation `indFDRep B` from any prime-to-`p` subgroup `C ≤ U ⧸ V` with `V' ≤ Q₀⁺`. -/
theorem q0CohomEulerChar_indFDRep_eq (p N : ℕ) [hp : Fact p.Prime] (hN : 0 < N)
    (U : OpenSubgroup (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N))
    (V : OpenNormalSubgroup U.toSubgroup)
    (hVplus : openSubgroupMap U V.toOpenSubgroup ≤ q0PlusOpenSubgroup p N)
    (C : Subgroup (U.toSubgroup ⧸ V.toSubgroup)) (hndvd : ¬ p ∣ Nat.card C)
    (B : FDRep (ZMod p) C) :
    q0CohomEulerChar p N hN U (QuotInflMod (indFDRep B)) (isAddPGroup_of_module_zmod p) =
      q0ArchEulerFactor p N U (QuotInflMod (indFDRep B)) := by
  let UC := q0ComapOpenSubgroup p N U V C
  let VC := q0ComapNormalSubgroup p N U V C
  let eUC := q0ComapOpenSubgroupEquiv p N U V C
  let eQ := q0ComapQuotEquiv p N U V C
  let B_UC : FDRep (ZMod p) (UC.toSubgroup ⧸ VC.toSubgroup) :=
    FDRep.of (B.ρ.comp eQ.toMonoidHom)
  have _ : CompactSpace U.toSubgroup := compactSpace_openSubgroup U
  have _ : TotallyDisconnectedSpace U.toSubgroup := Subtype.totallyDisconnectedSpace
  have hshapiro : ∀ n : ℕ,
      Nat.card (continuousCohomology n
          (ofDiscreteModule ℤ U.toSubgroup (QuotInflMod (indFDRep B)))) =
        Nat.card (continuousCohomology n
          (ofDiscreteModule ℤ UC.toSubgroup (QuotInflMod B_UC))) := fun n ↦
    natCard_cohom_quotInflMod_indFDRep_eq V C B VC eUC eQ
      (fun u ↦ Subtype.ext (q0ComapQuotEquiv_mk p N U V C u)) n
  have hcohom_eq : q0CohomEulerChar p N hN U (QuotInflMod (indFDRep B))
        (isAddPGroup_of_module_zmod p) =
      q0CohomEulerChar p N hN UC (QuotInflMod B_UC) (isAddPGroup_of_module_zmod p) := by
    apply Subtype.ext
    apply Units.ext
    rw [q0CohomEulerChar_val, q0CohomEulerChar_val]
    exact congrArg₂ (· / ·) (congrArg Nat.cast (hshapiro 1))
      (congrArg₂ (· * ·) (congrArg Nat.cast (hshapiro 0)) (congrArg Nat.cast (hshapiro 2)))
  have hVC_plus : openSubgroupMap UC VC.toOpenSubgroup ≤ q0PlusOpenSubgroup p N := by
    rw [openSubgroupMap_q0ComapNormalSubgroup]
    exact hVplus
  have hVC_cop : VC.toSubgroup.index.Coprime p := by
    rw [VC.toSubgroup.index_eq_card, Nat.card_congr eQ.toEquiv]
    exact (hp.out.coprime_iff_not_dvd.mpr hndvd).symm
  have hcop_UC : q0CohomEulerChar p N hN UC (QuotInflMod B_UC) (isAddPGroup_of_module_zmod p) =
      q0ArchEulerFactor p N UC (QuotInflMod B_UC) :=
    q0CohomEulerChar_eq_arch_of_coprime p N hN UC VC hVC_plus hVC_cop B_UC
  have harch_unit : q0ArchEulerFactor p N U (QuotInflMod (indFDRep B)) =
      q0ArchEulerFactor p N UC (QuotInflMod B_UC) := by
    apply Subtype.ext
    apply Units.ext
    rw [q0ArchEulerFactor_eq_zpow_sum, q0ArchEulerFactor_eq_zpow_sum,
      archimedeanEulerSum_indFDRep_eq p N U V C B B_UC
        ((quotInflModLinearEquiv B_UC).trans (pullFDRepEquiv eQ B)) (fun _ _ ↦ rfl)]
  exact hcohom_eq.trans (hcop_UC.trans harch_unit.symm)

end ShapiroAndMackey

end PaperLib.NumberTheory.EulerSystems.Kato.SouleCycleNorm

end
