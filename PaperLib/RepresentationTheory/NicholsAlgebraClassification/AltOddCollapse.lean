module

public import PaperLib.RepresentationTheory.NicholsAlgebraClassification.AltDiagonalCollapse
public import Mathlib.GroupTheory.SpecificGroups.Alternating
import PaperLib.RepresentationTheory.NicholsAlgebraClassification.AltOddUnits
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.GroupTheory.Perm.ViaEmbedding
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Factorization.Basic

/-!
# Odd-Order Non-Real Alternating Group Collapse

This module proves infinite-dimensionality of `BraidedNicholsAlgebra K (InducedYDModule K A_n σ ρ)`
for every non-identity odd-order element `σ ∈ alternatingGroup (Fin n)` (`n ≥ 5`) that is NOT real
in `A_n` (i.e. `¬ ∃ t : A_n, conjAct t σ = σ⁻¹`).
-/

namespace NicholsAlgebra

open Equiv

private lemma commute_noncommProd_right {α M : Type*} [Monoid M]
    (s : Finset α) (f : α → M) (comm : (s : Set α).Pairwise fun a b ↦ Commute (f a) (f b))
    (x : M) (hx : ∀ a ∈ s, Commute x (f a)) :
    Commute x (s.noncommProd f comm) := by
  induction s using Finset.cons_induction with
  | empty => simp [Commute.one_right]
  | cons a t hat ih =>
    rw [Finset.noncommProd_cons]
    exact (hx a (Finset.mem_cons_self a t)).mul_right
      (ih _ fun b hb ↦ hx b (Finset.mem_cons_of_mem hb))

private lemma commute_noncommProd_left {α M : Type*} [Monoid M]
    (s : Finset α) (f : α → M) (comm : (s : Set α).Pairwise fun a b ↦ Commute (f a) (f b))
    (x : M) (hx : ∀ a ∈ s, Commute (f a) x) :
    Commute (s.noncommProd f comm) x :=
  (commute_noncommProd_right s f comm x fun a ha ↦ (hx a ha).symm).symm

private lemma noncommProd_eq_mul_erase {α M : Type*} [DecidableEq α] [Monoid M]
    (s : Finset α) (a : α) (ha : a ∈ s) (f : α → M)
    (comm : (s : Set α).Pairwise fun x y ↦ Commute (f x) (f y)) :
    s.noncommProd f comm = f a * (s.erase a).noncommProd f
      (comm.mono (Finset.coe_subset.mpr (Finset.erase_subset a s))) := by
  have hcons : Finset.cons a (s.erase a) (Finset.notMem_erase a s) = s := by
    ext x
    simp only [Finset.mem_cons, Finset.mem_erase]
    constructor
    · rintro (rfl | ⟨_, hx⟩)
      · exact ha
      · exact hx
    · intro hx
      by_cases hxa : x = a
      · exact Or.inl hxa
      · exact Or.inr ⟨hxa, hx⟩
  have hcomm' : ((Finset.cons a (s.erase a) (Finset.notMem_erase a s) : Finset α) : Set α).Pairwise
      (fun x y ↦ Commute (f x) (f y)) := by rw [hcons]; exact comm
  calc s.noncommProd f comm
      = (Finset.cons a (s.erase a) (Finset.notMem_erase a s)).noncommProd f hcomm' :=
        Finset.noncommProd_congr hcons.symm (fun _ _ ↦ rfl) _
    _ = f a * (s.erase a).noncommProd f _ := Finset.noncommProd_cons _ _ _ _ _


universe u w

private lemma noncommProd_univ_subtype {M : Type*} [Monoid M]
    (F : Finset M) (hF : (F : Set M).Pairwise Commute)
    (hU : ((Finset.univ : Finset F) : Set F).Pairwise fun c₁ c₂ ↦ Commute c₁.1 c₂.1) :
    Finset.univ.noncommProd (fun c : F ↦ c.1) hU = F.noncommProd id hF := by
  have hm : (Finset.univ : Finset F).val.map (fun c : F ↦ c.1) = F.val.map id := by
    rw [Multiset.map_id]
    have hnd1 : ((Finset.univ : Finset F).val.map (fun c : F ↦ c.1)).Nodup :=
      (Finset.univ : Finset F).nodup.map Subtype.val_injective
    rw [Multiset.Nodup.ext hnd1 F.nodup]
    intro x
    simp only [Multiset.mem_map, Finset.mem_val, Finset.mem_univ, true_and]
    exact ⟨fun ⟨c, hc⟩ ↦ hc ▸ c.2, fun hx ↦ ⟨⟨x, hx⟩, rfl⟩⟩
  have hcong : ∀ (s₁ s₂ : Multiset M) (h₁ : Set.Pairwise {x | x ∈ s₁} Commute)
      (h₂ : Set.Pairwise {x | x ∈ s₂} Commute),
      s₁ = s₂ → s₁.noncommProd h₁ = s₂.noncommProd h₂ := by
    rintro s _ _ _ rfl; rfl
  exact hcong _ _ _ _ hm

private lemma exists_odd_cycle_unit_prod_hom {n : ℕ}
    {σ : alternatingGroup (Fin n)}
    [∀ c : σ.1.cycleFactorsFinset, NeZero c.1.support.card]
    (hcyc : ∀ c : σ.1.cycleFactorsFinset, c.1.IsCycle)
    (hord_eq : ∀ c : σ.1.cycleFactorsFinset, orderOf c.1 = c.1.support.card)
    (hσ_noncomm : σ.1 = Finset.univ.noncommProd (fun c : σ.1.cycleFactorsFinset ↦ c.1)
      (fun c₁ _ c₂ _ _ ↦ Perm.cycleFactorsFinset_mem_commute' σ.1 c₁.2 c₂.2)) :
    ∃ hProd : (∀ c : σ.1.cycleFactorsFinset, (ZMod c.1.support.card)ˣ) →* Perm (Fin n),
      (∀ a, Perm.sign (hProd a) =
        ∏ c : σ.1.cycleFactorsFinset, Perm.sign (multPermZMod c.1.support.card (a c))) ∧
      (∀ a, conjAct (hProd a) σ.1 =
        Finset.univ.noncommProd (fun c : σ.1.cycleFactorsFinset ↦ c.1 ^ (a c).1.val)
          (fun c₁ _ c₂ _ _ ↦ (Perm.cycleFactorsFinset_mem_commute' σ.1 c₁.2 c₂.2).pow_pow _ _)) ∧
      Function.Injective (fun a : ∀ c : σ.1.cycleFactorsFinset, (ZMod c.1.support.card)ˣ ↦
        conjAct (hProd a) σ.1) := by
  let F := σ.1.cycleFactorsFinset
  let L : F → ℕ := fun c ↦ c.1.support.card
  -- Build cycle embeddings embC c : ZMod (L c) ↪ Fin n and product hom hProd
  have hbase : ∀ c : F, ∃ x : Fin n, c.1 x ≠ x := fun c ↦ by
    obtain ⟨x, hx, _⟩ := hcyc c; exact ⟨x, hx⟩
  let x₀C : F → Fin n := fun c ↦ Classical.choose (hbase c)
  have hx₀_ne : ∀ c : F, c.1 (x₀C c) ≠ x₀C c := fun c ↦ Classical.choose_spec (hbase c)
  have hx₀_supp : ∀ c : F, x₀C c ∈ c.1.support := fun c ↦ Perm.mem_support.mpr (hx₀_ne c)
  have hpow_inj : ∀ c : F, Function.Injective (fun z : ZMod (L c) ↦ (c.1 ^ z.val) (x₀C c)) := by
    intro c z₁ z₂ hz
    have hdiff : ∀ (a b : ℕ), a < b → b < L c → (c.1 ^ a) (x₀C c) = (c.1 ^ b) (x₀C c) → False := by
      intro a b hab hb heq
      have hfix0 : (c.1 ^ (b - a)) (x₀C c) = x₀C c := by
        apply (c.1 ^ a).injective
        rw [← Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' (Nat.le_of_lt hab)]
        exact heq.symm
      have hfix_all : c.1 ^ (b - a) = 1 := by
        ext y : 1
        by_cases hy : y ∈ c.1.support
        · obtain ⟨k, hk⟩ := (hcyc c).sameCycle (hx₀_ne c) (Perm.mem_support.mp hy)
          rw [← hk]
          have hcomm_z : (c.1 ^ (b - a)) * (c.1 ^ k) = (c.1 ^ k) * (c.1 ^ (b - a)) := by
            rw [← zpow_natCast c.1 (b - a), ← zpow_add, add_comm, zpow_add]
          calc (c.1 ^ (b - a)) ((c.1 ^ k) (x₀C c))
              = ((c.1 ^ (b - a)) * (c.1 ^ k)) (x₀C c) := rfl
            _ = ((c.1 ^ k) * (c.1 ^ (b - a))) (x₀C c) := by rw [hcomm_z]
            _ = (c.1 ^ k) ((c.1 ^ (b - a)) (x₀C c)) := rfl
            _ = (c.1 ^ k) (x₀C c) := by rw [hfix0]
        · have hfy : c.1 y = y := Perm.notMem_support.mp hy
          have hr : ∀ r : ℕ, (c.1 ^ r) y = y := fun r ↦ by
            induction r with
            | zero => rfl
            | succ r ih => rw [pow_succ', Perm.mul_apply, ih, hfy]
          exact hr (b - a)
      have hdvd : L c ∣ b - a := by
        change c.1.support.card ∣ b - a
        rw [← hord_eq c]; exact orderOf_dvd_of_pow_eq_one hfix_all
      have hle : L c ≤ b - a := Nat.le_of_dvd (by omega) hdvd
      omega
    by_contra hne
    have hvne : z₁.val ≠ z₂.val := fun h ↦ hne (ZMod.val_injective (L c) h)
    rcases lt_or_gt_of_ne hvne with hlt | hgt
    · exact hdiff z₁.val z₂.val hlt (ZMod.val_lt z₂) hz
    · exact hdiff z₂.val z₁.val hgt (ZMod.val_lt z₁) hz.symm
  let embC : ∀ c : F, ZMod (L c) ↪ Fin n := fun c ↦ ⟨fun z ↦ (c.1 ^ z.val) (x₀C c), hpow_inj c⟩
  have hemb_range : ∀ c : F, Set.range (embC c) = (c.1.support : Set (Fin n)) := by
    intro c
    have hsub : Set.range (embC c) ⊆ (c.1.support : Set (Fin n)) := by
      rintro _ ⟨z, rfl⟩
      simp only [Finset.mem_coe, Perm.mem_support]
      intro hfix
      have hcomm : c.1 * (c.1 ^ z.val) = (c.1 ^ z.val) * c.1 := (Commute.refl c.1).pow_right z.val
      have h1 : (c.1 ^ z.val) (c.1 (x₀C c)) = (c.1 ^ z.val) (x₀C c) := by
        calc (c.1 ^ z.val) (c.1 (x₀C c)) = ((c.1 ^ z.val) * c.1) (x₀C c) := rfl
          _ = (c.1 * (c.1 ^ z.val)) (x₀C c) := by rw [← hcomm]
          _ = c.1 ((c.1 ^ z.val) (x₀C c)) := rfl
          _ = (c.1 ^ z.val) (x₀C c) := hfix
      exact hx₀_ne c ((c.1 ^ z.val).injective h1)
    have hfin : (Finset.image (embC c) Finset.univ) = c.1.support := by
      refine Finset.eq_of_subset_of_card_le ?_ ?_
      · intro x hx; rcases Finset.mem_image.mp hx with ⟨z, _, rfl⟩; exact hsub ⟨z, rfl⟩
      · rw [Finset.card_image_of_injective _ (embC c).injective, Finset.card_univ, ZMod.card (L c)]
    ext x
    constructor
    · exact fun hx ↦ hsub hx
    · intro hx
      have hx' : x ∈ Finset.image (embC c) Finset.univ := hfin.symm ▸ hx
      rcases Finset.mem_image.mp hx' with ⟨z, _, rfl⟩
      exact ⟨z, rfl⟩
  have hemb_pow : ∀ (c : F) (k : ℕ) (z : ZMod (L c)),
      (c.1 ^ k) (embC c z) = embC c (z + (k : ZMod (L c))) := by
    intro c k z
    change (c.1 ^ k) ((c.1 ^ z.val) (x₀C c)) = (c.1 ^ (z + (k : ZMod (L c))).val) (x₀C c)
    rw [← Perm.mul_apply, ← pow_add, add_comm k z.val]
    have hmod : z.val + k ≡ (z + (k : ZMod (L c))).val [MOD L c] := by
      rw [← ZMod.natCast_eq_natCast_iff]
      simp
    have heq : c.1 ^ (z.val + k) = c.1 ^ (z + (k : ZMod (L c))).val := by
      rw [pow_eq_pow_iff_modEq, hord_eq c]; exact hmod
    rw [heq]
  -- Define factor action fac c u = viaEmbeddingHom (embC c) (multPermZMod (L c) u)
  let fac : ∀ c : F, (ZMod (L c))ˣ →* Perm (Fin n) :=
    fun c ↦ (Perm.viaEmbeddingHom (embC c)).comp (multPermZMod (L c))
  have hfac_sign : ∀ (c : F) (u : (ZMod (L c))ˣ),
      Perm.sign (fac c u) = Perm.sign (multPermZMod (L c) u) := fun c u ↦ by
    change Perm.sign (Perm.viaEmbeddingHom (embC c) (multPermZMod (L c) u)) = _
    rw [Perm.viaEmbeddingHom_apply, Perm.viaEmbedding, Perm.sign_extendDomain]
  have hfac_fix_out : ∀ (c : F) (u : (ZMod (L c))ˣ) (x : Fin n),
      x ∉ c.1.support → fac c u x = x := fun c u x hx ↦
    Perm.viaEmbedding_apply_of_notMem _ _ x (by rw [hemb_range c]; exact hx)
  have hfac_disj : ∀ (c₁ c₂ : F), c₁ ≠ c₂ → ∀ u₁ u₂, Perm.Disjoint (fac c₁ u₁) (fac c₂ u₂) := by
    intro c₁ c₂ hne u₁ u₂ x
    by_cases hx : x ∈ c₁.1.support
    · right
      apply hfac_fix_out c₂ u₂ x
      intro hx2
      have hdisj := Perm.cycleFactorsFinset_pairwise_disjoint σ.1 c₁.2 c₂.2
        (fun h ↦ hne (Subtype.ext h))
      rcases hdisj x with h1 | h2
      · exact (Perm.mem_support.mp hx) h1
      · exact (Perm.mem_support.mp hx2) h2
    · left; exact hfac_fix_out c₁ u₁ x hx
  have hfac_conj_same : ∀ (c : F) (u : (ZMod (L c))ˣ),
      conjAct (fac c u) c.1 = c.1 ^ u.1.val := by
    intro c u
    ext x : 1
    by_cases hx : x ∈ c.1.support
    · have hxr : x ∈ Set.range (embC c) := by rw [hemb_range c]; exact hx
      rcases hxr with ⟨z, rfl⟩
      have h1 : (fac c u)⁻¹ (embC c z) = embC c (u⁻¹.1 * z) := by
        rw [← map_inv]; exact Perm.viaEmbedding_apply _ (embC c) z
      have h2 : c.1 (embC c (u⁻¹.1 * z)) = embC c (u⁻¹.1 * z + 1) := by
        simpa using hemb_pow c 1 (u⁻¹.1 * z)
      have h3 : fac c u (embC c (u⁻¹.1 * z + 1)) = embC c (z + u.1) := by
        rw [show fac c u (embC c (u⁻¹.1 * z + 1)) = embC c (u.1 * (u⁻¹.1 * z + 1)) from
          Perm.viaEmbedding_apply _ (embC c) _]
        congr 1; rw [mul_add, ← mul_assoc, Units.mul_inv, one_mul, mul_one]
      have h4 : (c.1 ^ u.1.val) (embC c z) = embC c (z + u.1) := by
        rw [hemb_pow c u.1.val z, ZMod.natCast_zmod_val]
      change fac c u (c.1 ((fac c u)⁻¹ (embC c z))) = (c.1 ^ u.1.val) (embC c z)
      rw [h1, h2, h3, h4]
    · have hf1 : (fac c u)⁻¹ x = x := by rw [← map_inv]; exact hfac_fix_out c u⁻¹ x hx
      have hf2 : c.1 x = x := Perm.notMem_support.mp hx
      have hf3 : fac c u x = x := hfac_fix_out c u x hx
      have hf4 : ∀ r : ℕ, (c.1 ^ r) x = x := fun r ↦ by
        induction r with
        | zero => rfl
        | succ r ih => rw [pow_succ', Perm.mul_apply, ih, hf2]
      change fac c u (c.1 ((fac c u)⁻¹ x)) = (c.1 ^ u.1.val) x
      rw [hf1, hf2, hf3, hf4]
  have hfac_comm_other : ∀ (c₁ c₂ : F), c₁ ≠ c₂ → ∀ u, Commute (fac c₁ u) c₂.1 := by
    intro c₁ c₂ hne u
    refine Perm.Disjoint.commute fun x ↦ ?_
    by_cases hx : x ∈ c₁.1.support
    · right
      have hdisj := Perm.cycleFactorsFinset_pairwise_disjoint σ.1 c₁.2 c₂.2
        (fun h ↦ hne (Subtype.ext h))
      rcases hdisj x with h1 | h2
      · exact absurd h1 (Perm.mem_support.mp hx)
      · exact h2
    · left; exact hfac_fix_out c₁ u x hx
  -- Product homomorphism hProd : (∀ c : F, (ZMod (L c))ˣ) →* Perm (Fin n)
  let hProdFun : (∀ c : F, (ZMod (L c))ˣ) → Perm (Fin n) := fun a ↦
    Finset.univ.noncommProd (fun c : F ↦ fac c (a c)) (fun c₁ _ c₂ _ hne ↦
      (hfac_disj c₁ c₂ hne (a c₁) (a c₂)).commute)
  have hProd_mul : ∀ a b : ∀ c : F, (ZMod (L c))ˣ, hProdFun (a * b) = hProdFun a * hProdFun b := by
    intro a b
    have hgen : ∀ (S : Finset F)
        (hSab : (S : Set F).Pairwise fun c₁ c₂ ↦
          Commute (fac c₁ ((a * b) c₁)) (fac c₂ ((a * b) c₂)))
        (hSa : (S : Set F).Pairwise fun c₁ c₂ ↦ Commute (fac c₁ (a c₁)) (fac c₂ (a c₂)))
        (hSb : (S : Set F).Pairwise fun c₁ c₂ ↦ Commute (fac c₁ (b c₁)) (fac c₂ (b c₂))),
        S.noncommProd (fun c : F ↦ fac c ((a * b) c)) hSab =
        S.noncommProd (fun c : F ↦ fac c (a c)) hSa *
        S.noncommProd (fun c : F ↦ fac c (b c)) hSb := by
      intro S
      induction S using Finset.cons_induction with
      | empty =>
        intro _ _ _
        rw [Finset.noncommProd_empty, Finset.noncommProd_empty, Finset.noncommProd_empty, mul_one]
      | cons c s hcs ih =>
        intro hSab hSa hSb
        rw [Finset.noncommProd_cons, Finset.noncommProd_cons, Finset.noncommProd_cons,
          ih (hSab.mono (Finset.coe_subset.mpr (Finset.subset_cons hcs)))
            (hSa.mono (Finset.coe_subset.mpr (Finset.subset_cons hcs)))
            (hSb.mono (Finset.coe_subset.mpr (Finset.subset_cons hcs)))]
        have hfb : fac c ((a * b) c) = fac c (a c) * fac c (b c) := map_mul (fac c) (a c) (b c)
        rw [hfb]
        let pa := s.noncommProd (fun c' : F ↦ fac c' (a c'))
          (hSa.mono (Finset.coe_subset.mpr (Finset.subset_cons hcs)))
        let pb := s.noncommProd (fun c' : F ↦ fac c' (b c'))
          (hSb.mono (Finset.coe_subset.mpr (Finset.subset_cons hcs)))
        have hcm : Commute (fac c (b c)) pa :=
          commute_noncommProd_right s _ _ _ fun c' hc' ↦
            (hfac_disj c c' (fun h ↦ hcs (h ▸ hc')) _ _).commute
        calc fac c (a c) * fac c (b c) * (pa * pb)
            = fac c (a c) * (fac c (b c) * pa) * pb := by group
          _ = fac c (a c) * (pa * fac c (b c)) * pb := by rw [hcm.eq]
          _ = (fac c (a c) * pa) * (fac c (b c) * pb) := by group
    exact hgen Finset.univ _ _ _
  let hProd : (∀ c : F, (ZMod (L c))ˣ) →* Perm (Fin n) :=
    { toFun := hProdFun
      map_one' := by
        dsimp only [hProdFun]
        have hgen : ∀ (S : Finset F)
            (hS : (S : Set F).Pairwise fun c₁ c₂ ↦ Commute (fac c₁ 1) (fac c₂ 1)),
            S.noncommProd (fun c : F ↦ fac c 1) hS = 1 := by
          intro S; induction S using Finset.cons_induction with
          | empty => intro _; rw [Finset.noncommProd_empty]
          | cons c s hcs ih =>
            intro hS
            rw [Finset.noncommProd_cons, map_one, one_mul,
              ih (hS.mono (Finset.coe_subset.mpr (Finset.subset_cons hcs)))]
        exact hgen Finset.univ _
      map_mul' := hProd_mul }
  have hProd_sign : ∀ a, Perm.sign (hProd a) = ∏ c : F, Perm.sign (multPermZMod (L c) (a c)) := by
    intro a
    calc Perm.sign (hProd a)
        = Perm.sign (Finset.univ.noncommProd (fun c : F ↦ fac c (a c))
            (fun c₁ _ c₂ _ hne ↦ (hfac_disj c₁ c₂ hne (a c₁) (a c₂)).commute)) := rfl
      _ = Finset.univ.noncommProd (fun c : F ↦ Perm.sign (fac c (a c))) _ :=
          Finset.map_noncommProd Finset.univ (fun c : F ↦ fac c (a c)) _ Perm.sign
      _ = ∏ c : F, Perm.sign (fac c (a c)) := Finset.noncommProd_eq_prod _ _
      _ = ∏ c : F, Perm.sign (multPermZMod (L c) (a c)) :=
          Finset.prod_congr rfl fun c _ ↦ hfac_sign c (a c)
  have hProd_conj_c : ∀ a (c : F), conjAct (hProd a) c.1 = c.1 ^ (a c).1.val := by
    intro a c
    have hsplit : hProd a = fac c (a c) *
        (Finset.univ.erase c).noncommProd (fun c' : F ↦ fac c' (a c'))
          (fun c₁ _ c₂ _ hne ↦ (hfac_disj c₁ c₂ hne _ _).commute) :=
      noncommProd_eq_mul_erase Finset.univ c (Finset.mem_univ c) (fun c' : F ↦ fac c' (a c'))
        (fun c₁ _ c₂ _ hne ↦ (hfac_disj c₁ c₂ hne _ _).commute)
    have hrest_comm : Commute
        ((Finset.univ.erase c).noncommProd (fun c' : F ↦ fac c' (a c'))
          (fun c₁ _ c₂ _ hne ↦ (hfac_disj c₁ c₂ hne _ _).commute)) c.1 :=
      commute_noncommProd_left (Finset.univ.erase c) _ _ _ fun c' hc' ↦
        hfac_comm_other c' c (Finset.ne_of_mem_erase hc') (a c')
    rw [hsplit, conjAct_mul_left, (conjAct_eq_self_iff_commute _ _).mpr hrest_comm,
      hfac_conj_same c (a c)]
  have hProd_conj_σ : ∀ a, conjAct (hProd a) σ.1 =
      Finset.univ.noncommProd (fun c : F ↦ c.1 ^ (a c).1.val)
        (fun c₁ _ c₂ _ _ ↦ (Perm.cycleFactorsFinset_mem_commute' σ.1 c₁.2 c₂.2).pow_pow _ _) := by
    intro a
    let φ : Perm (Fin n) →* Perm (Fin n) := (MulAut.conj (hProd a)).toMonoidHom
    calc conjAct (hProd a) σ.1 = φ σ.1 := rfl
      _ = φ (Finset.univ.noncommProd (fun c : F ↦ c.1)
            (fun c₁ _ c₂ _ _ ↦ Perm.cycleFactorsFinset_mem_commute' σ.1 c₁.2 c₂.2)) :=
          congrArg φ hσ_noncomm
      _ = Finset.univ.noncommProd (fun c : F ↦ φ c.1) _ :=
          Finset.map_noncommProd Finset.univ (fun c : F ↦ c.1) _ φ
      _ = Finset.univ.noncommProd (fun c : F ↦ c.1 ^ (a c).1.val) _ :=
          Finset.noncommProd_congr rfl (fun c _ ↦ hProd_conj_c a c) _
  have hProd_conj_inj : Function.Injective (fun a : ∀ c : F, (ZMod (L c))ˣ ↦
      conjAct (hProd a) σ.1) := by
    intro a b hab
    funext c
    have heval : ∀ g : ∀ c : F, (ZMod (L c))ˣ,
        (conjAct (hProd g) σ.1) (embC c 0) = embC c (g c).1 := by
      intro g
      rw [hProd_conj_σ g]
      have hsplit : Finset.univ.noncommProd (fun c' : F ↦ c'.1 ^ (g c').1.val)
            (fun c₁ _ c₂ _ _ ↦ (Perm.cycleFactorsFinset_mem_commute' σ.1 c₁.2 c₂.2).pow_pow _ _) =
          c.1 ^ (g c).1.val *
            (Finset.univ.erase c).noncommProd (fun c' : F ↦ c'.1 ^ (g c').1.val)
              (fun c₁ _ c₂ _ _ ↦
                (Perm.cycleFactorsFinset_mem_commute' σ.1 c₁.2 c₂.2).pow_pow _ _) :=
        noncommProd_eq_mul_erase Finset.univ c (Finset.mem_univ c) _ _
      rw [hsplit, Perm.mul_apply]
      have hfix_rest : ∀ (S : Finset F)
          (hS : (S : Set F).Pairwise fun c₁ c₂ ↦
            Commute (c₁.1 ^ (g c₁).1.val) (c₂.1 ^ (g c₂).1.val)),
          c ∉ S → (S.noncommProd (fun c' : F ↦ c'.1 ^ (g c').1.val) hS) (embC c 0) = embC c 0 := by
        intro S
        induction S using Finset.cons_induction with
        | empty => intro _ _; rw [Finset.noncommProd_empty]; rfl
        | cons c' s hc's ih =>
          intro hS hcS
          have hne' : c ≠ c' := fun h ↦ hcS (by simp [h])
          have hc_s : c ∉ s := fun h ↦ hcS (Finset.mem_cons_of_mem h)
          rw [Finset.noncommProd_cons, Perm.mul_apply,
            ih (hS.mono (Finset.coe_subset.mpr (Finset.subset_cons hc's))) hc_s]
          have hnot_supp : embC c 0 ∉ c'.1.support := by
            have hdisj := Perm.cycleFactorsFinset_pairwise_disjoint σ.1 c.2 c'.2
              (fun h ↦ hne' (Subtype.ext h))
            intro hmem
            have hmemc : embC c 0 ∈ c.1.support := by
              rw [← Finset.mem_coe, ← hemb_range c]; exact ⟨0, rfl⟩
            rcases hdisj (embC c 0) with h1 | h2
            · exact (Perm.mem_support.mp hmemc) h1
            · exact (Perm.mem_support.mp hmem) h2
          have hfix1 : c'.1 (embC c 0) = embC c 0 := Perm.notMem_support.mp hnot_supp
          have hr : ∀ r : ℕ, (c'.1 ^ r) (embC c 0) = embC c 0 := fun r ↦ by
            induction r with
            | zero => rfl
            | succ r ihr => rw [pow_succ', Perm.mul_apply, ihr, hfix1]
          exact hr _
      have hfr := hfix_rest (Finset.univ.erase c)
        (fun c₁ _ c₂ _ _ ↦ (Perm.cycleFactorsFinset_mem_commute' σ.1 c₁.2 c₂.2).pow_pow _ _)
        (Finset.notMem_erase c Finset.univ)
      rw [hfr, hemb_pow c (g c).1.val 0, zero_add, ZMod.natCast_zmod_val]
    have h1 := congrArg (fun f : Perm (Fin n) ↦ f (embC c 0)) hab
    rw [heval a, heval b] at h1
    exact Units.ext ((embC c).injective h1)
  exact ⟨hProd, hProd_sign, hProd_conj_σ, hProd_conj_inj⟩

private lemma odd_nonreal_caseI_prod_one
    {K : Type u} [Field K]
    {F : Type*} [Fintype F]
    (L : F → ℕ) [∀ c : F, NeZero (L c)]
    (hL_pos : ∀ c : F, 0 < L c)
    (lamC : F → K)
    (hlam_ord : ∀ c : F, orderOf (lamC c) ∣ L c)
    (a u4 : ∀ c : F, (ZMod (L c))ˣ)
    (ha_mod3proj : ∀ c : F,
      ZMod.castHom (Nat.ordProj_dvd (L c) 3) (ZMod (ordProj[3] (L c))) (a c).1 = -1)
    (ha_inv_mod3proj : ∀ c : F,
      ZMod.castHom (Nat.ordProj_dvd (L c) 3) (ZMod (ordProj[3] (L c))) (a c)⁻¹.1 = -1)
    (hu4_val : ∀ c : F, (u4 c).1 = (4 : ZMod (L c)))
    (m : ℕ) (hm_pos : 0 < m)
    (h4m_mod : 4 ^ m ≡ 1 [MOD Finset.univ.lcm (fun c : F ↦ orderOf (lamC c))])
    (h4m_dvd : Finset.univ.lcm (fun c : F ↦ orderOf (lamC c)) ∣ 4 ^ m - 1)
    (hgeom4 : 3 * ∑ r ∈ Finset.range m, 4 ^ r = 4 ^ m - 1) :
    (∏ i : Bool × Fin m, ∏ j : Bool × Fin m,
      ∏ c : F, (lamC c) ^
        ((((if j.1 then a else 1) * u4 ^ j.2.1) c)⁻¹ *
          (((if i.1 then a else 1) * u4 ^ i.2.1) c)).1.val) = 1 := by
  set dC : F → ℕ := fun c ↦ orderOf (lamC c)
  set D : ℕ := Finset.univ.lcm dC
  have hdC_pos : ∀ c : F, 0 < dC c := fun c ↦ Nat.pos_of_dvd_of_pos (hlam_ord c) (hL_pos c)
  let xFam : Bool × Fin m → (∀ c : F, (ZMod (L c))ˣ) := fun p ↦
    (if p.1 then a else 1) * u4 ^ p.2.1
  change (∏ i : Bool × Fin m, ∏ j : Bool × Fin m,
    ∏ c : F, (lamC c) ^ (((xFam j c)⁻¹ * xFam i c).1.val)) = 1
  trans (∏ c : F, (lamC c) ^ (∑ i : Bool × Fin m, ∑ j : Bool × Fin m,
      ((xFam j c)⁻¹ * xFam i c).1.val))
  · calc (∏ i : Bool × Fin m, ∏ j : Bool × Fin m,
          ∏ c : F, (lamC c) ^ (((xFam j c)⁻¹ * xFam i c).1.val))
        = ∏ i : Bool × Fin m, ∏ c : F, ∏ j : Bool × Fin m,
            (lamC c) ^ (((xFam j c)⁻¹ * xFam i c).1.val) :=
          Finset.prod_congr rfl fun i _ ↦ Finset.prod_comm
      _ = ∏ c : F, ∏ i : Bool × Fin m, ∏ j : Bool × Fin m,
            (lamC c) ^ (((xFam j c)⁻¹ * xFam i c).1.val) := Finset.prod_comm
      _ = ∏ c : F, (lamC c) ^ (∑ i : Bool × Fin m, ∑ j : Bool × Fin m,
            ((xFam j c)⁻¹ * xFam i c).1.val) :=
          Finset.prod_congr rfl fun c _ ↦ by simp_rw [Finset.prod_pow_eq_pow_sum]
  · refine Finset.prod_eq_one fun c _ ↦ ?_
    rw [← orderOf_dvd_iff_pow_eq_one]
    change dC c ∣ _
    rw [← ZMod.natCast_eq_zero_iff]
    let πc : ZMod (L c) →+* ZMod (dC c) := ZMod.castHom (hlam_ord c) (ZMod (dC c))
    have hcast_term : ∀ i j : Bool × Fin m,
        ((((xFam j c)⁻¹ * xFam i c).1.val : ℕ) : ZMod (dC c)) =
          πc ((xFam j c)⁻¹.1 * (xFam i c).1) := fun i j ↦ by
      rw [← map_natCast πc, ZMod.natCast_zmod_val, Units.val_mul]
    rw [Nat.cast_sum]
    simp_rw [Nat.cast_sum, hcast_term]
    -- Factor double sum over Bool × Fin m into Bool-factor * Fin m-factor in ZMod (dC c)
    have hfactor : (∑ i : Bool × Fin m, ∑ j : Bool × Fin m,
          πc ((xFam j c)⁻¹.1 * (xFam i c).1)) =
        (2 + πc (a c).1 + πc (a c)⁻¹.1) *
          (∑ r₁ : Fin m, ∑ r₂ : Fin m,
            πc (((u4 c) ^ r₂.1)⁻¹.1 * ((u4 c) ^ r₁.1).1)) := by
      simp_rw [Fintype.sum_prod_type]
      have hterm : ∀ (b₁ b₂ : Bool) (r₁ r₂ : Fin m),
          πc ((xFam (b₂, r₂) c)⁻¹.1 * (xFam (b₁, r₁) c).1) =
            (πc ((if b₂ then (a c)⁻¹.1 else 1) * (if b₁ then (a c).1 else 1))) *
              (πc (((u4 c) ^ r₂.1)⁻¹.1 * ((u4 c) ^ r₁.1).1)) := by
        intro b₁ b₂ r₁ r₂
        rw [← map_mul]
        congr 1
        cases b₁ <;> cases b₂
        · simp [xFam]
        · simp [xFam, mul_inv_rev]; ring
        · simp [xFam]; ring
        · simp only [xFam, ↓reduceIte, Pi.mul_apply, Pi.pow_apply, mul_inv_rev,
            Units.val_mul, Units.inv_mul, one_mul]
          rw [← mul_assoc, mul_assoc _ (a c)⁻¹.1 (a c).1, Units.inv_mul, mul_one]
      simp_rw [hterm]
      calc (∑ b₁ : Bool, ∑ r₁ : Fin m, ∑ b₂ : Bool, ∑ r₂ : Fin m,
            πc ((if b₂ then (a c)⁻¹.1 else 1) * (if b₁ then (a c).1 else 1)) *
              πc (((u4 c) ^ r₂.1)⁻¹.1 * ((u4 c) ^ r₁.1).1))
          = (∑ b₁ : Bool, ∑ b₂ : Bool,
              πc ((if b₂ then (a c)⁻¹.1 else 1) * (if b₁ then (a c).1 else 1))) *
            (∑ r₁ : Fin m, ∑ r₂ : Fin m,
              πc (((u4 c) ^ r₂.1)⁻¹.1 * ((u4 c) ^ r₁.1).1)) := by
            simp_rw [Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun b₁ _ ↦ ?_
            rw [Finset.sum_comm]
        _ = (2 + πc (a c).1 + πc (a c)⁻¹.1) *
            (∑ r₁ : Fin m, ∑ r₂ : Fin m,
              πc (((u4 c) ^ r₂.1)⁻¹.1 * ((u4 c) ^ r₁.1).1)) := by
            congr 1
            simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true, mul_one, one_mul,
              map_one, Units.inv_mul]
            ring
    rw [hfactor]
    -- Evaluate the Fin m double sum = m * ∑ r ∈ range m, 4 ^ r in ZMod (dC c)
    have h4m_dc : ((4 : ZMod (dC c)) ^ m) = 1 := by
      have hdvd : dC c ∣ D := Finset.dvd_lcm (Finset.mem_univ c)
      have hmod := h4m_mod.of_dvd hdvd
      simpa using (ZMod.natCast_eq_natCast_iff _ 1 (dC c)).mpr hmod
    have hinv_u4 : ∀ r₁ r₂ : Fin m,
        πc (((u4 c) ^ r₂.1)⁻¹.1 * ((u4 c) ^ r₁.1).1) =
          (4 : ZMod (dC c)) ^ ((r₁.1 + m - r₂.1) % m) := by
      intro r₁ r₂
      have h4r2 : πc ((u4 c) ^ r₂.1).1 = (4 : ZMod (dC c)) ^ r₂.1 := by
        rw [Units.val_pow_eq_pow_val, map_pow, hu4_val c, map_ofNat πc 4]
      have h4r1 : πc ((u4 c) ^ r₁.1).1 = (4 : ZMod (dC c)) ^ r₁.1 := by
        rw [Units.val_pow_eq_pow_val, map_pow, hu4_val c, map_ofNat πc 4]
      have hmul1 : πc (((u4 c) ^ r₂.1)⁻¹.1 * ((u4 c) ^ r₁.1).1) *
          (4 : ZMod (dC c)) ^ r₂.1 = (4 : ZMod (dC c)) ^ r₁.1 := by
        rw [← h4r2, ← map_mul, mul_comm _ (((u4 c) ^ r₁.1).1), mul_assoc,
          Units.inv_mul, mul_one, h4r1]
      have hmul2 : (4 : ZMod (dC c)) ^ ((r₁.1 + m - r₂.1) % m) *
          (4 : ZMod (dC c)) ^ r₂.1 = (4 : ZMod (dC c)) ^ r₁.1 := by
        rw [← pow_add]
        have hmod_m : (r₁.1 + m - r₂.1) % m + r₂.1 ≡ r₁.1 [MOD m] := by
          have h1 := Nat.mod_modEq (r₁.1 + m - r₂.1) m
          have h2 : r₁.1 + m - r₂.1 + r₂.1 = r₁.1 + m := by omega
          calc (r₁.1 + m - r₂.1) % m + r₂.1
              ≡ r₁.1 + m - r₂.1 + r₂.1 [MOD m] := h1.add_right _
            _ = r₁.1 + m := h2
            _ ≡ r₁.1 [MOD m] := by rw [Nat.ModEq, Nat.add_mod_right]
        have hrem : ∀ k : ℕ,
            (4 : ZMod (dC c)) ^ k = (4 : ZMod (dC c)) ^ (k % m) := fun k ↦ by
          conv_lhs => rw [← Nat.div_add_mod k m, pow_add, pow_mul, h4m_dc, one_pow, one_mul]
        rw [hrem, hrem r₁.1, hmod_m]
      have hu4_unit : IsUnit ((4 : ZMod (dC c)) ^ r₂.1) := by
        rw [← h4r2]; exact ((u4 c) ^ r₂.1).isUnit.map πc
      exact hu4_unit.mul_right_cancel (hmul1.trans hmul2.symm)
    simp_rw [hinv_u4]
    have hsum_m : (∑ r₁ : Fin m, ∑ r₂ : Fin m,
          (4 : ZMod (dC c)) ^ ((r₁.1 + m - r₂.1) % m)) =
        (m : ZMod (dC c)) * ((∑ r ∈ Finset.range m, 4 ^ r : ℕ) : ZMod (dC c)) := by
      have hrow : ∀ r₁ : Fin m,
          (∑ r₂ : Fin m, (4 : ZMod (dC c)) ^ ((r₁.1 + m - r₂.1) % m)) =
            ((∑ r ∈ Finset.range m, 4 ^ r : ℕ) : ZMod (dC c)) := by
        intro r₁
        have hbij : Function.Bijective (fun r₂ : Fin m ↦
            (⟨(r₁.1 + m - r₂.1) % m, Nat.mod_lt _ hm_pos⟩ : Fin m)) := by
          refine Finite.injective_iff_bijective.mp fun j₁ j₂ hj ↦ Fin.ext ?_
          have h1 : (r₁.1 + m - j₁.1) % m = (r₁.1 + m - j₂.1) % m := congrArg Fin.val hj
          have h2 : r₁.1 + m - j₁.1 ≡ r₁.1 + m - j₂.1 [MOD m] := h1
          have h3 := h2.add_right (j₁.1 + j₂.1)
          have hl : r₁.1 + m - j₁.1 + (j₁.1 + j₂.1) = r₁.1 + m + j₂.1 := by omega
          have hr : r₁.1 + m - j₂.1 + (j₁.1 + j₂.1) = r₁.1 + m + j₁.1 := by omega
          rw [hl, hr] at h3
          have h4 := Nat.ModEq.add_left_cancel' (r₁.1 + m) h3
          rw [Nat.ModEq, Nat.mod_eq_of_lt j₂.2, Nat.mod_eq_of_lt j₁.2] at h4
          exact h4.symm
        have hsum := Fintype.sum_equiv (Equiv.ofBijective _ hbij)
          (fun r₂ : Fin m ↦ (4 : ZMod (dC c)) ^ ((r₁.1 + m - r₂.1) % m))
          (fun r : Fin m ↦ (4 : ZMod (dC c)) ^ r.1) fun _ ↦ rfl
        rw [hsum, Fin.sum_univ_eq_sum_range]
        push_cast; rfl
      simp_rw [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hsum_m]
    -- Now show (2 + πc a + πc a⁻¹) * (m * S) = 0 in ZMod (dC c)
    set S := ∑ r ∈ Finset.range m, 4 ^ r
    have hd_3S : dC c ∣ 3 * S := by
      rw [hgeom4]; exact dvd_trans (Finset.dvd_lcm (Finset.mem_univ c)) h4m_dvd
    by_cases h3dc : 3 ∣ dC c
    · by_cases h9dc : 9 ∣ dC c
      · -- 9 ∣ dC c ∣ 4^m - 1 ⇒ 3 ∣ m ⇒ dC c ∣ m * S
        have h9_4m : 9 ∣ 4 ^ m - 1 := dvd_trans h9dc (dvd_trans
          (Finset.dvd_lcm (Finset.mem_univ c)) h4m_dvd)
        have h3m : 3 ∣ m := by
          have hmod9 : 4 ^ m % 9 = 1 := by
            have h1 := Nat.one_le_pow m 4 (by omega)
            have h2 := Nat.mod_eq_zero_of_dvd h9_4m
            omega
          have hpow9 : ∀ k : ℕ, 4 ^ k % 9 = (4 ^ (k % 3)) % 9 := fun k ↦ by
            conv_lhs =>
              rw [← Nat.div_add_mod k 3, pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod]
            norm_num
          rw [hpow9 m] at hmod9
          have hrem : m % 3 < 3 := Nat.mod_lt m (by omega)
          interval_cases hr : m % 3
          · exact Nat.dvd_of_mod_eq_zero hr
          · simp at hmod9
          · simp at hmod9
        rcases h3m with ⟨q', hq'⟩
        have hd_mS : dC c ∣ m * S := by
          rw [hq', show 3 * q' * S = q' * (3 * S) by ring]
          exact dvd_mul_of_dvd_right hd_3S q'
        have hzero : ((m : ZMod (dC c)) * (S : ZMod (dC c))) = 0 := by
          rw [← Nat.cast_mul, ZMod.natCast_eq_zero_iff]; exact hd_mS
        rw [hzero, mul_zero]
      · -- 3 ∣ dC c ∧ ¬ 9 ∣ dC c: 3 ∣ (2 + a_c + a_c⁻¹) and (dC c / 3) ∣ S
        have h3_Lc : 3 ∣ L c := dvd_trans h3dc (hlam_ord c)
        have h3_q3 : 3 ∣ ordProj[3] (L c) := by
          have hge : 1 ≤ (L c).factorization 3 :=
            (Nat.prime_three.pow_dvd_iff_le_factorization
              (Nat.ne_of_gt (hL_pos c))).mp (by simpa using h3_Lc)
          exact (dvd_pow_self 3 (by omega)).trans (Nat.pow_dvd_pow 3 hge)
        have h3_sum : 3 ∣ (2 + πc (a c).1 + πc (a c)⁻¹.1).val := by
          rw [← ZMod.natCast_eq_zero_iff]
          let f1 : ZMod (dC c) →+* ZMod 3 := ZMod.castHom h3dc (ZMod 3)
          let f2 : ZMod (L c) →+* ZMod 3 :=
            (ZMod.castHom h3_q3 (ZMod 3)).comp
              (ZMod.castHom (Nat.ordProj_dvd (L c) 3) (ZMod (ordProj[3] (L c))))
          have hcomp : ∀ x : ZMod (L c), f1 (πc x) = f2 x := fun x ↦
            zmod_ringHom_eq (f1.comp πc) f2 x
          have hval : ((2 + πc (a c).1 + πc (a c)⁻¹.1).val : ZMod 3) =
              f1 (2 + πc (a c).1 + πc (a c)⁻¹.1) := by
            have _ : NeZero (dC c) := ⟨Nat.ne_of_gt (hdC_pos c)⟩
            rw [← map_natCast f1, ZMod.natCast_zmod_val]
          rw [hval, map_add, map_add, map_ofNat f1 2, hcomp, hcomp]
          dsimp only [f2]
          rw [RingHom.comp_apply, RingHom.comp_apply, ha_mod3proj c, ha_inv_mod3proj c,
            map_neg, map_one]
          decide
        rcases h3dc with ⟨r', hr'⟩
        have hcop3r' : Nat.Coprime 3 r' :=
          Nat.prime_three.coprime_iff_not_dvd.mpr fun h3r ↦ h9dc (by
            rcases h3r with ⟨t', ht'⟩; exact ⟨t', by rw [hr', ht']; ring⟩)
        have hr'_dvd_S : r' ∣ S := by
          have : 3 * r' ∣ 3 * S := hr' ▸ hd_3S
          exact (Nat.mul_dvd_mul_iff_left (by omega : 0 < 3)).mp this
        have hd_prod : dC c ∣ (2 + πc (a c).1 + πc (a c)⁻¹.1).val * S :=
          dvd_trans (dvd_of_eq hr') (mul_dvd_mul h3_sum hr'_dvd_S)
        have _ : NeZero (dC c) := ⟨Nat.ne_of_gt (hdC_pos c)⟩
        have hzero : (2 + πc (a c).1 + πc (a c)⁻¹.1) * (S : ZMod (dC c)) = 0 := by
          rw [← ZMod.natCast_zmod_val (2 + πc (a c).1 + πc (a c)⁻¹.1), ← Nat.cast_mul,
            ZMod.natCast_eq_zero_iff]
          exact hd_prod
        calc (2 + πc (a c).1 + πc (a c)⁻¹.1) * ((m : ZMod (dC c)) * (S : ZMod (dC c)))
            = (m : ZMod (dC c)) *
                ((2 + πc (a c).1 + πc (a c)⁻¹.1) * (S : ZMod (dC c))) := by
              ring
          _ = 0 := by rw [hzero, mul_zero]
    · -- ¬ 3 ∣ dC c: dC c ∣ S
      have hcop3 : Nat.Coprime 3 (dC c) := Nat.prime_three.coprime_iff_not_dvd.mpr h3dc
      have hd_S : dC c ∣ S := hcop3.symm.dvd_of_dvd_mul_left hd_3S
      have hzero : (S : ZMod (dC c)) = 0 := (ZMod.natCast_eq_zero_iff S (dC c)).mpr hd_S
      rw [hzero, mul_zero, mul_zero]

private lemma not_finite_inducedYD_of_odd_nonreal_caseI
    {K : Type u} [Field K] [CharZero K]
    {W : Type w} [AddCommGroup W] [Module K W]
    {n : ℕ} {σ : alternatingGroup (Fin n)}
    (hodd : Odd (orderOf σ))
    (hnonreal : ¬ ∃ t : alternatingGroup (Fin n), conjAct t σ = σ⁻¹)
    (ρ : Subgroup.centralizer ({σ} : Set (alternatingGroup (Fin n))) →* (W ≃ₗ[K] W))
    {w : W} (hw0 : w ≠ 0)
    (lamC : σ.1.cycleFactorsFinset → K)
    (hlamC_ord : ∀ c : σ.1.cycleFactorsFinset, (lamC c) ^ c.1.support.card = 1)
    (hlamC_ne : ∀ c : σ.1.cycleFactorsFinset, lamC c ≠ 0)
    [∀ c : σ.1.cycleFactorsFinset, NeZero c.1.support.card]
    (hProd : (∀ c : σ.1.cycleFactorsFinset, (ZMod c.1.support.card)ˣ) →* Perm (Fin n))
    (hProd_sign : ∀ a, Perm.sign (hProd a) =
      ∏ c : σ.1.cycleFactorsFinset, Perm.sign (multPermZMod c.1.support.card (a c)))
    (hProd_conj_σ : ∀ a, conjAct (hProd a) σ.1 =
      Finset.univ.noncommProd (fun c : σ.1.cycleFactorsFinset ↦ c.1 ^ (a c).1.val)
        (fun c₁ _ c₂ _ _ ↦ (Perm.cycleFactorsFinset_mem_commute' σ.1 c₁.2 c₂.2).pow_pow _ _))
    (hProd_conj_inj : Function.Injective
      (fun a : ∀ c : σ.1.cycleFactorsFinset, (ZMod c.1.support.card)ˣ ↦
        conjAct (hProd a) σ.1))
    (hact_hProd : ∀ (a : ∀ c : σ.1.cycleFactorsFinset, (ZMod c.1.support.card)ˣ)
      (ha : hProd a ∈ alternatingGroup (Fin n)),
      MonoidAlgebra.single (conjAct (⟨hProd a, ha⟩ : alternatingGroup (Fin n)) σ) (1 : K) •
        InducedYDModule.single ρ ⟨σ, self_mem_conjClass σ⟩ w =
        (∏ c : σ.1.cycleFactorsFinset, (lamC c) ^ (a c).1.val) •
          InducedYDModule.single ρ ⟨σ, self_mem_conjClass σ⟩ w)
    (hL_odd : ∀ c : σ.1.cycleFactorsFinset, Odd c.1.support.card)
    (hL_pos : ∀ c : σ.1.cycleFactorsFinset, 0 < c.1.support.card)
    (hL_dvd_ord : ∀ c : σ.1.cycleFactorsFinset, c.1.support.card ∣ orderOf σ)
    (hord_eq : ∀ c : σ.1.cycleFactorsFinset, orderOf c.1 = c.1.support.card)
    (hσ_noncomm : σ.1 = Finset.univ.noncommProd (fun c : σ.1.cycleFactorsFinset ↦ c.1)
      (fun c₁ _ c₂ _ _ ↦ Perm.cycleFactorsFinset_mem_commute' σ.1 c₁.2 c₂.2))
    (h3d : 3 ∣ orderOf (∏ c : σ.1.cycleFactorsFinset, lamC c))
    (hd_dvd_D : orderOf (∏ c : σ.1.cycleFactorsFinset, lamC c) ∣
      Finset.univ.lcm (fun c : σ.1.cycleFactorsFinset ↦ orderOf (lamC c)))
    (hD_pos : 0 < Finset.univ.lcm (fun c : σ.1.cycleFactorsFinset ↦ orderOf (lamC c)))
    (hD_dvd_ord : Finset.univ.lcm (fun c : σ.1.cycleFactorsFinset ↦ orderOf (lamC c)) ∣ orderOf σ)
    (hord_lamD' : orderOf ((∏ c : σ.1.cycleFactorsFinset, lamC c) ^
      ordCompl[3] (Finset.univ.lcm (fun c : σ.1.cycleFactorsFinset ↦ orderOf (lamC c)))) = 3)
    (hlamCD'_mod : ∀ (c : σ.1.cycleFactorsFinset) {a b : ℕ},
      a ≡ b [MOD ordProj[3] c.1.support.card] →
      ((lamC c) ^ ordCompl[3]
        (Finset.univ.lcm (fun c' : σ.1.cycleFactorsFinset ↦ orderOf (lamC c')))) ^ a =
      ((lamC c) ^ ordCompl[3]
        (Finset.univ.lcm (fun c' : σ.1.cycleFactorsFinset ↦ orderOf (lamC c')))) ^ b)
    (hCaseI : ∃ (c₀ : σ.1.cycleFactorsFinset) (p : ℕ),
      p.Prime ∧ 5 ≤ p ∧ Odd (c₀.1.support.card.factorization p)) :
    ¬ Module.Finite K
      (BraidedNicholsAlgebra K (InducedYDModule K (alternatingGroup (Fin n)) σ ρ)) := by
  let F := σ.1.cycleFactorsFinset
  let L : F → ℕ := fun c ↦ c.1.support.card
  let lam : K := ∏ c : F, lamC c
  let dC : F → ℕ := fun c ↦ orderOf (lamC c)
  let D : ℕ := Finset.univ.lcm dC
  let D' := ordCompl[3] D
  have hlam_ord : ∀ c : F, dC c ∣ L c := fun c ↦ orderOf_dvd_of_pow_eq_one (hlamC_ord c)
  have hD_odd : Odd D := hodd.of_dvd_nat hD_dvd_ord
  let x₀ : conjClass (alternatingGroup (Fin n)) σ := ⟨σ, self_mem_conjClass σ⟩
  let v₀ : InducedYDModule K (alternatingGroup (Fin n)) σ ρ := InducedYDModule.single ρ x₀ w
  obtain ⟨c₀, p, hp, hp5, he_odd⟩ := hCaseI
  set e := (L c₀).factorization p
  set pe := ordProj[p] (L c₀)
  set rest := ordCompl[p] (L c₀)
  have hpe_eq : pe = p ^ e := rfl
  have hL0_eq : p ^ e * rest = L c₀ := Nat.ordProj_mul_ordCompl_eq_self (L c₀) p
  have hrest_odd : Odd rest := (hL_odd c₀).of_dvd_nat (Nat.ordCompl_dvd (L c₀) p)
  have _ : NeZero rest := ⟨Nat.ne_of_gt (Nat.ordCompl_pos p (Nat.ne_of_gt (hL_pos c₀)))⟩
  have _ : Fact p.Prime := ⟨hp⟩
  have hcop_pr : Nat.Coprime p rest := Nat.coprime_ordCompl hp (Nat.ne_of_gt (hL_pos c₀))
  obtain ⟨b₀', hb₀'_sign, hb₀'_rest⟩ :=
    exists_odd_sign_multPerm_prime p hp5 e rest he_odd hrest_odd hcop_pr
  let eCongr : ZMod (p ^ e * rest) ≃+* ZMod (L c₀) := ZMod.ringEquivCongr hL0_eq
  let b₀ : (ZMod (L c₀))ˣ := Units.map eCongr.toMonoidHom b₀'
  have hb₀_sign : Perm.sign (multPermZMod (L c₀) b₀) = -1 := by
    have hconj : eCongr.toEquiv.permCongr (multPermZMod (p ^ e * rest) b₀') =
        multPermZMod (L c₀) b₀ := by
      ext x
      change eCongr (b₀'.1 * eCongr.symm x) = eCongr b₀'.1 * x
      rw [map_mul, RingEquiv.apply_symm_apply]
    rw [← hconj, Perm.sign_permCongr, hb₀'_sign]
  have hb₀_mod_rest : ZMod.castHom (Nat.ordCompl_dvd (L c₀) p) (ZMod rest) b₀.1 = 1 := by
    let f : ZMod (p ^ e * rest) →+* ZMod rest :=
      (ZMod.castHom (Nat.ordCompl_dvd (L c₀) p) (ZMod rest)).comp eCongr.toRingHom
    have h1 : f b₀'.1 = ZMod.castHom (dvd_mul_left rest (p ^ e)) (ZMod rest) b₀'.1 :=
      zmod_ringHom_eq f _ b₀'.1
    simpa [f, b₀] using h1.trans hb₀'_rest
  -- Note: hProd (fun _ ↦ -1) inverts σ.1, so has sign -1 (by non-reality in A_n)!
  have hneg1_sign : Perm.sign (hProd (fun _ ↦ -1)) = -1 := by
    have hinv : conjAct (hProd (fun _ ↦ -1)) σ.1 = (σ.1)⁻¹ := by
      rw [hProd_conj_σ (fun _ ↦ -1)]
      conv_rhs => rw [hσ_noncomm]
      have hgen : ∀ (S : Finset F)
          (hS : (S : Set F).Pairwise fun c₁ c₂ ↦ Commute c₁.1 c₂.1)
          (hS' : (S : Set F).Pairwise fun c₁ c₂ ↦
            Commute (c₁.1 ^ ((-1 : (ZMod (L c₁))ˣ).1.val))
              (c₂.1 ^ ((-1 : (ZMod (L c₂))ˣ).1.val))),
          (S.noncommProd (fun c : F ↦ c.1) hS)⁻¹ =
          S.noncommProd (fun c : F ↦ c.1 ^ ((-1 : (ZMod (L c))ˣ).1.val)) hS' := by
        intro S; induction S using Finset.cons_induction with
        | empty =>
          intro _ _
          rw [Finset.noncommProd_empty, Finset.noncommProd_empty, inv_one]
        | cons c s hcs ih =>
          intro hS hS'
          rw [Finset.noncommProd_cons, Finset.noncommProd_cons, mul_inv_rev,
            ih (hS.mono (Finset.coe_subset.mpr (Finset.subset_cons hcs)))
              (hS'.mono (Finset.coe_subset.mpr (Finset.subset_cons hcs)))]
          have hcm : Commute (c.1)⁻¹
              (s.noncommProd (fun c' : F ↦ c'.1 ^ ((-1 : (ZMod (L c'))ˣ).1.val))
                (hS'.mono (Finset.coe_subset.mpr (Finset.subset_cons hcs)))) :=
            commute_noncommProd_right s _ _ _ fun c' _ ↦
              (Perm.cycleFactorsFinset_mem_commute' σ.1 c.2 c'.2).inv_left.pow_right _
          rw [← hcm.eq]
          congr 1
          have hval : ((-1 : (ZMod (L c))ˣ).1.val) = L c - 1 := by
            have hcast :
                ((-1 : (ZMod (L c))ˣ).1 : ZMod (L c)) = ((L c - 1 : ℕ) : ZMod (L c)) := by
              have h1 : (L c - 1 : ℕ) + 1 = L c := Nat.sub_add_cancel (hL_pos c)
              have h2 : ((L c - 1 : ℕ) : ZMod (L c)) + ((1 : ℕ) : ZMod (L c)) = 0 := by
                rw [← Nat.cast_add, h1, ZMod.natCast_self]
              rw [Nat.cast_one] at h2
              exact (eq_neg_of_add_eq_zero_left h2).symm
            have hlt : L c - 1 < L c := Nat.sub_lt (hL_pos c) Nat.one_pos
            have := congrArg ZMod.val hcast
            simpa [ZMod.val_natCast_of_lt hlt] using this
          rw [hval]
          apply mul_left_cancel (a := c.1)
          dsimp only [L]
          rw [mul_inv_cancel, ← pow_succ', Nat.sub_add_cancel (hL_pos c), ← hord_eq c,
            pow_orderOf_eq_one]
      exact (hgen Finset.univ _ _).symm
    rcases Int.units_eq_one_or (Perm.sign (hProd (fun _ ↦ -1))) with h1 | h2
    · exfalso
      exact hnonreal ⟨⟨hProd (fun _ ↦ -1), Perm.mem_alternatingGroup.mpr h1⟩, Subtype.ext hinv⟩
    · exact h2
  -- Define a : ∀ c, (ZMod (L c))ˣ with a c₀ = -b₀ and a c = -1 for c ≠ c₀
  let singleB : ∀ c : F, (ZMod (L c))ˣ := fun c ↦ if h : c = c₀ then h ▸ b₀ else 1
  let a : ∀ c : F, (ZMod (L c))ˣ := (fun _ ↦ -1) * singleB
  have ha_sign : Perm.sign (hProd a) = 1 := by
    rw [show a = (fun _ ↦ -1) * singleB from rfl, map_mul, map_mul, hneg1_sign, hProd_sign]
    have hsingle : (∏ c : F, Perm.sign (multPermZMod (L c) (singleB c))) = -1 := by
      rw [Finset.prod_eq_single c₀]
      · simp [singleB, hb₀_sign]
      · intro c _ hne; simp [singleB, hne]
      · intro h; exact absurd (Finset.mem_univ c₀) h
    rw [hsingle]; decide
  -- On every c : F, a c ≡ -1 [MOD ordProj[3] (L c)]
  have ha_mod3proj : ∀ c : F,
      ZMod.castHom (Nat.ordProj_dvd (L c) 3) (ZMod (ordProj[3] (L c))) (a c).1 = -1 := by
    intro c
    by_cases hc : c = c₀
    · subst hc
      have hq3_dvd_rest : ordProj[3] (L c) ∣ rest := by
        have hcop3p : Nat.Coprime (ordProj[3] (L c)) (p ^ e) := by
          have h3p : Nat.Coprime 3 p := (Nat.prime_three.coprime_iff_not_dvd.mpr (by
            intro hd
            have := (Nat.dvd_prime hp).mp hd
            omega))
          exact (h3p.pow_left _).pow_right e
        have hdvd : ordProj[3] (L c) ∣ p ^ e * rest := by
          rw [hL0_eq]; exact Nat.ordProj_dvd (L c) 3
        exact hcop3p.dvd_of_dvd_mul_left hdvd
      have hb_q3 : ZMod.castHom (Nat.ordProj_dvd (L c) 3)
          (ZMod (ordProj[3] (L c))) b₀.1 = 1 := by
        let f : ZMod (L c) →+* ZMod (ordProj[3] (L c)) :=
          (ZMod.castHom hq3_dvd_rest (ZMod (ordProj[3] (L c)))).comp
            (ZMod.castHom (Nat.ordCompl_dvd (L c) p) (ZMod rest))
        rw [zmod_ringHom_eq (ZMod.castHom (Nat.ordProj_dvd (L c) 3)
          (ZMod (ordProj[3] (L c)))) f b₀.1]
        dsimp only [f]
        rw [RingHom.comp_apply, hb₀_mod_rest, map_one]
      have ha_eq : (a c).1 = -b₀.1 := by simp [a, singleB]
      rw [ha_eq, map_neg, hb_q3]
    · have ha_eq : (a c).1 = -1 := by simp [a, singleB, hc]
      rw [ha_eq, map_neg, map_one]
  have ha_inv_mod3proj : ∀ c : F,
      ZMod.castHom (Nat.ordProj_dvd (L c) 3) (ZMod (ordProj[3] (L c))) (a c)⁻¹.1 = -1 := by
    intro c
    have h1 := congrArg (ZMod.castHom (Nat.ordProj_dvd (L c) 3)
      (ZMod (ordProj[3] (L c)))) (a c).mul_inv
    rw [map_mul, map_one, ha_mod3proj c, neg_mul, one_mul] at h1
    exact neg_eq_iff_eq_neg.mp h1
  -- Build u4 on each cycle and m = orderOf (4 : (ZMod D)ˣ)
  have _ : NeZero D := ⟨Nat.ne_of_gt hD_pos⟩
  have hcop4D : Nat.Coprime 4 D := by
    have h2 : Nat.Coprime 2 D := Nat.prime_two.coprime_iff_not_dvd.mpr (by
      rcases hD_odd with ⟨r, hr⟩; omega)
    simpa using h2.pow_left 2
  let u4D : (ZMod D)ˣ := ZMod.unitOfCoprime 4 hcop4D
  set m := orderOf u4D
  have hm_pos : 0 < m := orderOf_pos u4D
  have h4m_mod : 4 ^ m ≡ 1 [MOD D] := by
    rw [← ZMod.natCast_eq_natCast_iff]
    have h1 : (u4D ^ m : (ZMod D)ˣ) = 1 := pow_orderOf_eq_one u4D
    simpa [u4D] using congrArg (fun x : (ZMod D)ˣ ↦ (x : ZMod D)) h1
  have h4m_dvd : D ∣ 4 ^ m - 1 :=
    (Nat.modEq_iff_dvd' (Nat.one_le_pow m 4 (by omega))).mp h4m_mod.symm
  have hgeom4 : 3 * ∑ r ∈ Finset.range m, 4 ^ r = 4 ^ m - 1 := by
    induction m with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
      have h1 : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by omega)
      omega
  let u2 : ∀ c : F, (ZMod (L c))ˣ := fun c ↦
    ZMod.unitOfCoprime 2 (Nat.prime_two.coprime_iff_not_dvd.mpr (by
      rcases hL_odd c with ⟨r, hr⟩; change ¬ 2 ∣ c.1.support.card; omega))
  let u4 : ∀ c : F, (ZMod (L c))ˣ := u2 ^ 2
  have hu4_sign : Perm.sign (hProd u4) = 1 := by
    rw [show u4 = u2 ^ 2 from rfl, map_pow, map_pow]
    rcases Int.units_eq_one_or (Perm.sign (hProd u2)) with h | h <;> simp [h]
  have hu4_val : ∀ c : F, (u4 c).1 = (4 : ZMod (L c)) := fun c ↦ by
    simp only [u4, Pi.pow_apply, Units.val_pow_eq_pow_val, u2, ZMod.coe_unitOfCoprime]
    norm_num
  -- Family on I = Bool × Fin m
  let xFam : Bool × Fin m → (∀ c : F, (ZMod (L c))ˣ) := fun p ↦
    (if p.1 then a else 1) * u4 ^ p.2.1
  have hxFam_mem : ∀ p : Bool × Fin m, hProd (xFam p) ∈ alternatingGroup (Fin n) := by
    intro ⟨b, r⟩
    rw [Perm.mem_alternatingGroup, show xFam (b, r) = (if b then a else 1) * u4 ^ r.1 from rfl,
      map_mul, map_pow, map_mul, map_pow, hu4_sign, one_pow, mul_one]
    cases b <;> simp [ha_sign]
  let tFam : Bool × Fin m → alternatingGroup (Fin n) := fun p ↦ ⟨hProd (xFam p), hxFam_mem p⟩
  let q : Matrix (Bool × Fin m) (Bool × Fin m) K :=
    Matrix.of fun i j ↦ ∏ c : F, (lamC c) ^ (((xFam j c)⁻¹ * xFam i c).1.val)
  have hq_ne : ∀ i j, q i j ≠ 0 := fun i j ↦
    Finset.prod_ne_zero_iff.mpr fun c _ ↦ pow_ne_zero _ (hlamC_ne c)
  have hact : ∀ i j, MonoidAlgebra.single (conjAct ((tFam j)⁻¹ * tFam i) σ) (1 : K) • v₀ =
      q i j • v₀ := by
    intro i j
    have hsub : (tFam j)⁻¹ * tFam i =
        ⟨hProd ((xFam j)⁻¹ * xFam i), by
          rw [map_mul, map_inv]; exact mul_mem (inv_mem (tFam j).2) (tFam i).2⟩ := by
      apply Subtype.ext
      change (hProd (xFam j))⁻¹ * hProd (xFam i) = hProd ((xFam j)⁻¹ * xFam i)
      rw [← map_inv, ← map_mul]
    rw [hsub]
    exact hact_hProd ((xFam j)⁻¹ * xFam i) _
  -- Verify hinj
  have hinj : Function.Injective (fun i : Bool × Fin m ↦ conjAct (tFam i) σ) := by
    intro ⟨b₁, r₁⟩ ⟨b₂, r₂⟩ hij
    have hperm : conjAct (hProd (xFam (b₁, r₁))) σ.1 = conjAct (hProd (xFam (b₂, r₂))) σ.1 :=
      congrArg Subtype.val hij
    have hxeq : xFam (b₁, r₁) = xFam (b₂, r₂) := hProd_conj_inj hperm
    -- Pick c₁ ∈ F with 3 ∣ dC c₁ (exists since 3 ∣ d ∣ D = lcm dC)
    have h3_D : 3 ∣ D := dvd_trans h3d hd_dvd_D
    have hex3 : ∃ c₁ : F, 3 ∣ dC c₁ := by
      by_contra hno; push Not at hno
      have hlcm_not : ∀ x y : ℕ, ¬ 3 ∣ x → ¬ 3 ∣ y → ¬ 3 ∣ Nat.lcm x y := by
        intro x y hx hy h
        have hmul : 3 ∣ x * y := by
          rw [← Nat.gcd_mul_lcm x y]; exact dvd_mul_of_dvd_right h _
        exact (Nat.prime_three.dvd_mul.mp hmul).elim hx hy
      have hnot3 : ∀ S : Finset F, ¬ 3 ∣ S.lcm dC := by
        intro S; induction S using Finset.induction_on with
        | empty => simp
        | insert c s _ ih =>
          rw [Finset.lcm_insert]
          exact hlcm_not _ _ (hno c) ih
      exact hnot3 Finset.univ h3_D
    obtain ⟨c₁, h3_dc₁⟩ := hex3
    have h3_L1 : 3 ∣ L c₁ := dvd_trans h3_dc₁ (hlam_ord c₁)
    have hb_eq : b₁ = b₂ := by
      have hc1_eq := congrFun hxeq c₁
      have hcast := congrArg (fun u : (ZMod (L c₁))ˣ ↦
        ZMod.castHom h3_L1 (ZMod 3) u.1) hc1_eq
      have h3_q3 : 3 ∣ ordProj[3] (L c₁) := by
        have hge : 1 ≤ (L c₁).factorization 3 :=
          (Nat.prime_three.pow_dvd_iff_le_factorization
            (Nat.ne_of_gt (hL_pos c₁))).mp (by simpa using h3_L1)
        exact dvd_pow_self 3 (by omega) |>.trans (Nat.pow_dvd_pow 3 hge)
      have ha_mod3 : ZMod.castHom h3_L1 (ZMod 3) (a c₁).1 = -1 := by
        let f : ZMod (L c₁) →+* ZMod 3 :=
          (ZMod.castHom h3_q3 (ZMod 3)).comp
            (ZMod.castHom (Nat.ordProj_dvd (L c₁) 3) (ZMod (ordProj[3] (L c₁))))
        rw [zmod_ringHom_eq (ZMod.castHom h3_L1 (ZMod 3)) f (a c₁).1]
        dsimp only [f]
        rw [RingHom.comp_apply, ha_mod3proj c₁, map_neg, map_one]
      have hu4_mod3 : ZMod.castHom h3_L1 (ZMod 3) (u4 c₁).1 = 1 := by
        rw [hu4_val c₁]
        change ZMod.castHom h3_L1 (ZMod 3) ((4 : ℕ) : ZMod (L c₁)) = 1
        rw [map_natCast]; decide
      dsimp only [xFam] at hcast
      simp only [Pi.mul_apply, Pi.pow_apply, Units.val_mul, Units.val_pow_eq_pow_val,
        map_mul, map_pow, hu4_mod3, one_pow, mul_one] at hcast
      cases b₁ <;> cases b₂
      · rfl
      · simp only [Bool.false_eq_true, ↓reduceIte, Pi.one_apply, Units.val_one, map_one,
          ha_mod3] at hcast
        exact absurd hcast (by decide)
      · simp only [↓reduceIte, Bool.false_eq_true, Pi.one_apply, Units.val_one, map_one,
          ha_mod3] at hcast
        exact absurd hcast (by decide)
      · rfl
    subst hb_eq
    have hr_eq : r₁ = r₂ := by
      have hu_eq : u4 ^ r₁.1 = u4 ^ r₂.1 := mul_left_cancel hxeq
      have hmod_dc : ∀ c : F, 4 ^ r₁.1 ≡ 4 ^ r₂.1 [MOD dC c] := by
        intro c
        have hc_eq := congrFun hu_eq c
        have hcast := congrArg (fun u : (ZMod (L c))ˣ ↦
          ZMod.castHom (hlam_ord c) (ZMod (dC c)) u.1) hc_eq
        simp only [Pi.pow_apply, Units.val_pow_eq_pow_val, map_pow, hu4_val c,
          map_ofNat] at hcast
        rw [← ZMod.natCast_eq_natCast_iff]
        simpa [Nat.cast_pow] using hcast
      have hmod_D : 4 ^ r₁.1 ≡ 4 ^ r₂.1 [MOD D] := by
        have hdiv : ∀ (x y : ℕ), x ≤ y → (∀ c : F, x ≡ y [MOD dC c]) → x ≡ y [MOD D] := by
          intro x y hxy hmod
          rw [Nat.modEq_iff_dvd' hxy]
          refine Finset.lcm_dvd fun c _ ↦ (Nat.modEq_iff_dvd' hxy).mp (hmod c)
        rcases le_total (4 ^ r₁.1) (4 ^ r₂.1) with hle | hle
        · exact hdiv _ _ hle hmod_dc
        · exact (hdiv _ _ hle fun c ↦ (hmod_dc c).symm).symm
      have hu4D_eq : u4D ^ r₁.1 = u4D ^ r₂.1 := by
        apply Units.ext
        simpa [u4D] using (ZMod.natCast_eq_natCast_iff _ _ D).mpr hmod_D
      have hrmod : r₁.1 ≡ r₂.1 [MOD m] := pow_eq_pow_iff_modEq.mp hu4D_eq
      exact Fin.ext (by
        rw [Nat.ModEq, Nat.mod_eq_of_lt r₁.2, Nat.mod_eq_of_lt r₂.2] at hrmod; exact hrmod)
    rw [hr_eq]
  have hprod : ∏ i : Bool × Fin m, ∏ j : Bool × Fin m, q i j = 1 :=
    odd_nonreal_caseI_prod_one L hL_pos lamC hlam_ord a u4 ha_mod3proj ha_inv_mod3proj
      hu4_val m hm_pos h4m_mod h4m_dvd hgeom4
  -- Verify hpair: raise q (false, 0) (b, r) * q (b, r) (false, 0) to D'
  let i₀ : Bool × Fin m := (false, ⟨0, hm_pos⟩)
  have hpair : ∀ j : Bool × Fin m, j ≠ i₀ → q i₀ j * q j i₀ ≠ 1 := by
    intro ⟨b, r⟩ _ h1
    have h1D' : (q i₀ (b, r) * q (b, r) i₀) ^ D' = 1 := by rw [h1, one_pow]
    -- Pick single integer inv4r with inv4r * 4^r ≡ 1 [MOD orderOf σ]
    have hN_pos : 0 < orderOf σ := by rcases hodd with ⟨k', hk'⟩; omega
    have _ : NeZero (orderOf σ) := ⟨Nat.ne_of_gt hN_pos⟩
    have hcop4N : Nat.Coprime (4 ^ r.1) (orderOf σ) := by
      have h2 : Nat.Coprime 2 (orderOf σ) := Nat.prime_two.coprime_iff_not_dvd.mpr (by
        rcases hodd with ⟨k', hk'⟩; omega)
      have h4 : Nat.Coprime 4 (orderOf σ) := by simpa using h2.pow_left 2
      exact h4.pow_left r.1
    let u4N : (ZMod (orderOf σ))ˣ := ZMod.unitOfCoprime (4 ^ r.1) hcop4N
    let inv4r : ℕ := u4N⁻¹.1.val
    have hinv4r_mod : inv4r * 4 ^ r.1 ≡ 1 [MOD orderOf σ] := by
      rw [← ZMod.natCast_eq_natCast_iff]
      simp [inv4r, u4N]
    -- For every c : F, compute ((lamC c)^D')^(exp_c) uniformly via (-1)^b * (inv4r + 4^r)
    have hfac_c : ∀ c : F,
        ((lamC c) ^ (((xFam (b, r) c)⁻¹ * xFam i₀ c).1.val) *
          (lamC c) ^ (((xFam i₀ c)⁻¹ * xFam (b, r) c).1.val)) ^ D' =
        ((lamC c) ^ D') ^
          (if b then (orderOf σ - 1) * (inv4r + 4 ^ r.1) else inv4r + 4 ^ r.1) := by
      intro c
      rw [← pow_add, ← pow_mul, mul_comm _ D', pow_mul]
      apply hlamCD'_mod c
      have hq3_dvd_N : ordProj[3] (L c) ∣ orderOf σ :=
        dvd_trans (Nat.ordProj_dvd (L c) 3) (hL_dvd_ord c)
      let πq : ZMod (L c) →+* ZMod (ordProj[3] (L c)) :=
        ZMod.castHom (Nat.ordProj_dvd (L c) 3) _
      rw [← ZMod.natCast_eq_natCast_iff]
      have hcast_z : ∀ u : (ZMod (L c))ˣ, (u.1.val : ZMod (ordProj[3] (L c))) = πq u.1 :=
        fun u ↦ by rw [← map_natCast πq, ZMod.natCast_zmod_val]
      have hu4r_q : πq ((u4 c) ^ r.1).1 = ((4 ^ r.1 : ℕ) : ZMod (ordProj[3] (L c))) := by
        rw [Units.val_pow_eq_pow_val, map_pow, hu4_val c, map_ofNat πq 4]; push_cast; rfl
      have hu4r_inv_q : πq (((u4 c) ^ r.1)⁻¹.1) = (inv4r : ZMod (ordProj[3] (L c))) := by
        have hmul1 : πq (((u4 c) ^ r.1)⁻¹.1) *
            ((4 ^ r.1 : ℕ) : ZMod (ordProj[3] (L c))) = 1 := by
          rw [← hu4r_q, ← map_mul, Units.inv_mul, map_one]
        have hmul2 : (inv4r : ZMod (ordProj[3] (L c))) *
            ((4 ^ r.1 : ℕ) : ZMod (ordProj[3] (L c))) = 1 := by
          have hmod := hinv4r_mod.of_dvd hq3_dvd_N
          simpa using (ZMod.natCast_eq_natCast_iff _ 1 _).mpr hmod
        have hunit : IsUnit ((4 ^ r.1 : ℕ) : ZMod (ordProj[3] (L c))) := by
          rw [← hu4r_q]; exact ((u4 c) ^ r.1).isUnit.map πq
        exact hunit.mul_right_cancel (hmul1.trans hmul2.symm)
      have hNsub : ((orderOf σ - 1 : ℕ) : ZMod (ordProj[3] (L c))) = -1 := by
        have h1 : ((orderOf σ - 1 : ℕ) : ZMod (ordProj[3] (L c))) +
            ((1 : ℕ) : ZMod (ordProj[3] (L c))) = 0 := by
          rw [← Nat.cast_add, Nat.sub_add_cancel hN_pos, ZMod.natCast_eq_zero_iff]
          exact hq3_dvd_N
        rw [Nat.cast_one] at h1
        exact eq_neg_of_add_eq_zero_left h1
      have hπ_a : πq (a c).1 = -1 := ha_mod3proj c
      have hπ_ainv : πq (a c)⁻¹.1 = -1 := ha_inv_mod3proj c
      rw [Nat.cast_add, hcast_z, hcast_z]
      have hi0 : xFam i₀ c = 1 := by simp [xFam, i₀]
      cases b
      · simp only [xFam, hi0, Bool.false_eq_true, ↓reduceIte, Pi.mul_apply, Pi.one_apply,
          Pi.pow_apply, one_mul, mul_one, inv_one, hu4r_inv_q, hu4r_q, Nat.cast_add]
      · simp only [xFam, hi0, ↓reduceIte, Pi.mul_apply, Pi.pow_apply, mul_one, inv_one,
          one_mul, mul_inv_rev, Units.val_mul, map_mul, hπ_a, hπ_ainv,
          hu4r_inv_q, hu4r_q, Nat.cast_mul, Nat.cast_add, hNsub]
        ring
    have hprod_D' : (q i₀ (b, r) * q (b, r) i₀) ^ D' =
        (lam ^ D') ^ (if b then (orderOf σ - 1) * (inv4r + 4 ^ r.1) else inv4r + 4 ^ r.1) := by
      simp only [q, Matrix.of_apply, ← Finset.prod_mul_distrib, ← Finset.prod_pow]
      simp_rw [hfac_c]
      rw [← Finset.prod_pow, ← Finset.prod_pow]
    rw [hprod_D'] at h1D'
    have h3_dvd_exp :
        3 ∣ (if b then (orderOf σ - 1) * (inv4r + 4 ^ r.1) else inv4r + 4 ^ r.1) := by
      rw [← hord_lamD']; exact orderOf_dvd_of_pow_eq_one h1D'
    -- Show the exponent is NOT 0 mod 3!
    have h3_N : 3 ∣ orderOf σ := dvd_trans (dvd_trans h3d hd_dvd_D) hD_dvd_ord
    have hinv4_mod3 : (inv4r : ZMod 3) = 1 := by
      have hmod := (hinv4r_mod.of_dvd h3_N)
      have h1 := (ZMod.natCast_eq_natCast_iff _ 1 3).mpr hmod
      have h4_3 : ((4 ^ r.1 : ℕ) : ZMod 3) = 1 := by
        rw [Nat.cast_pow]; have : ((4 : ℕ) : ZMod 3) = 1 := by decide
        rw [this, one_pow]
      simpa [Nat.cast_mul, h4_3] using h1
    have h4r_mod3 : ((4 ^ r.1 : ℕ) : ZMod 3) = 1 := by
      rw [Nat.cast_pow]; have : ((4 : ℕ) : ZMod 3) = 1 := by decide
      rw [this, one_pow]
    have hNsub_3 : ((orderOf σ - 1 : ℕ) : ZMod 3) = 2 := by
      have h1 : ((orderOf σ - 1 : ℕ) : ZMod 3) + ((1 : ℕ) : ZMod 3) = 0 := by
        rw [← Nat.cast_add, Nat.sub_add_cancel hN_pos, ZMod.natCast_eq_zero_iff]
        exact h3_N
      rw [Nat.cast_one] at h1
      have : (2 : ZMod 3) + 1 = 0 := by decide
      linear_combination h1 - this
    have hzero3 : ((if b then (orderOf σ - 1) * (inv4r + 4 ^ r.1)
        else inv4r + 4 ^ r.1 : ℕ) : ZMod 3) = 0 :=
      (ZMod.natCast_eq_zero_iff _ 3).mpr h3_dvd_exp
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.cast_add, hinv4_mod3, h4r_mod3] at hzero3
      exact absurd hzero3 (by decide)
    · simp only [↓reduceIte, Nat.cast_mul, Nat.cast_add,
        hNsub_3, hinv4_mod3, h4r_mod3] at hzero3
      exact absurd hzero3 (by decide)
  exact not_finite_inducedYD_of_conj_family ρ i₀ tFam hinj hw0 q hq_ne hact hprod hpair

public section

/-- Under standard Lean axioms, collapse for all non-identity odd-order non-real elements of
`alternatingGroup (Fin n)`
(`n ≥ 5`). -/
theorem not_finite_inducedYD_of_odd_nonreal_alternating
    {K : Type u} [Field K] [CharZero K] [IsAlgClosed K]
    {W : Type w} [AddCommGroup W] [Module K W] [Module.Finite K W] [Nontrivial W]
    {n : ℕ} (hn : 5 ≤ n) {σ : alternatingGroup (Fin n)} (hσ : σ ≠ 1)
    (hodd : Odd (orderOf σ))
    (hnonreal : ¬ ∃ t : alternatingGroup (Fin n), conjAct t σ = σ⁻¹)
    (ρ : Subgroup.centralizer ({σ} : Set (alternatingGroup (Fin n))) →* (W ≃ₗ[K] W)) :
    ¬ Module.Finite K
      (BraidedNicholsAlgebra K (InducedYDModule K (alternatingGroup (Fin n)) σ ρ)) := by
  set F := σ.1.cycleFactorsFinset
  let L : F → ℕ := fun c ↦ c.1.support.card
  have hcyc : ∀ c : F, c.1.IsCycle := fun c ↦ (Perm.mem_cycleFactorsFinset_iff.mp c.2).1
  have hord_eq : ∀ c : F, orderOf c.1 = L c := fun c ↦ (hcyc c).orderOf
  have hL_ge2 : ∀ c : F, 2 ≤ L c := fun c ↦ (hcyc c).two_le_card_support
  have hL_dvd_ord : ∀ c : F, L c ∣ orderOf σ := by
    intro c
    rw [← hord_eq c, orderOf_dvd_iff_pow_eq_one]
    have hσ_ord : σ.1 ^ orderOf σ = 1 := by exact_mod_cast pow_orderOf_eq_one σ
    have hc_eq := (Perm.mem_cycleFactorsFinset_iff.mp c.2).2
    have hpow_eq : ∀ (r : ℕ) (a : Fin n), a ∈ c.1.support →
        (c.1 ^ r) a = (σ.1 ^ r) a ∧ (c.1 ^ r) a ∈ c.1.support := by
      intro r; induction r with
      | zero => intro a ha; exact ⟨rfl, ha⟩
      | succ r ih =>
        intro a ha; obtain ⟨h1, h2⟩ := ih a ha
        rw [pow_succ', Perm.mul_apply, pow_succ', Perm.mul_apply, hc_eq _ h2, h1]
        exact ⟨rfl, by rw [← h1, ← hc_eq _ h2]; exact Perm.apply_mem_support.mpr h2⟩
    ext a : 1
    by_cases ha : a ∈ c.1.support
    · rw [(hpow_eq _ a ha).1, hσ_ord]
    · have hfix : c.1 a = a := Perm.notMem_support.mp ha
      have hr : ∀ r : ℕ, (c.1 ^ r) a = a := fun r ↦ by
        induction r with
        | zero => rfl
        | succ r ih => rw [pow_succ', Perm.mul_apply, ih, hfix]
      exact hr _
  have hL_odd : ∀ c : F, Odd (L c) := fun c ↦ hodd.of_dvd_nat (hL_dvd_ord c)
  have hL_ge3 : ∀ c : F, 3 ≤ L c := fun c ↦ by
    have h2 := hL_ge2 c; rcases hL_odd c with ⟨r, hr⟩; omega
  have hL_pos : ∀ c : F, 0 < L c := fun c ↦ by have := hL_ge3 c; omega
  have _ : ∀ c : F, NeZero (L c) := fun c ↦ ⟨Nat.ne_of_gt (hL_pos c)⟩
  have hsign_c : ∀ c : F, Perm.sign c.1 = 1 := fun c ↦ by
    rw [(hcyc c).sign, (hL_odd c).neg_one_pow]; decide
  -- Embed each cycle c : F into alternatingGroup (Fin n) and centralizer {σ}
  let cA : F → alternatingGroup (Fin n) := fun c ↦ ⟨c.1, Perm.mem_alternatingGroup.mpr (hsign_c c)⟩
  have hcomm_c : ∀ c₁ c₂ : F, Commute (cA c₁) (cA c₂) := fun c₁ c₂ ↦
    Subtype.ext (Perm.cycleFactorsFinset_mem_commute' σ.1 c₁.2 c₂.2)
  have hσ_noncomm : σ.1 = Finset.univ.noncommProd (fun c : F ↦ c.1)
      (fun c₁ _ c₂ _ _ ↦ Perm.cycleFactorsFinset_mem_commute' σ.1 c₁.2 c₂.2) := by
    have h1 := Perm.cycleFactorsFinset_noncommProd (f := σ.1)
    exact h1.symm.trans (noncommProd_univ_subtype F _ _).symm
  have hcA_prod : σ = Finset.univ.noncommProd cA (fun c₁ _ c₂ _ _ ↦ hcomm_c c₁ c₂) := by
    apply Subtype.ext
    rw [hσ_noncomm]
    simpa using (Finset.map_noncommProd Finset.univ cA
      (fun c₁ _ c₂ _ _ ↦ hcomm_c c₁ c₂) (alternatingGroup (Fin n)).subtype).symm
  have hcA_cent : ∀ c : F, cA c ∈ Subgroup.centralizer ({σ} : Set (alternatingGroup (Fin n))) := by
    intro c
    rw [Subgroup.mem_centralizer_iff]
    rintro _ rfl
    rw [hcA_prod]
    exact (commute_noncommProd_right Finset.univ cA _ _ fun c' _ ↦ hcomm_c c c').symm
  let cC : F → Subgroup.centralizer ({σ} : Set (alternatingGroup (Fin n))) :=
    fun c ↦ ⟨cA c, hcA_cent c⟩
  have hcC_comm : ∀ c₁ c₂ : F, Commute (cC c₁) (cC c₂) := fun c₁ c₂ ↦ Subtype.ext (hcomm_c c₁ c₂)
  let σC : Subgroup.centralizer ({σ} : Set (alternatingGroup (Fin n))) :=
    ⟨σ, Subgroup.mem_centralizer_iff.mpr fun _ hm ↦ by rw [Set.mem_singleton_iff.mp hm]⟩
  have hσC_prod : σC = Finset.univ.noncommProd cC (fun c₁ _ c₂ _ _ ↦ hcC_comm c₁ c₂) := by
    apply Subtype.ext
    have hmap := Finset.map_noncommProd Finset.univ cC (fun c₁ _ c₂ _ _ ↦ hcC_comm c₁ c₂)
      (Subgroup.centralizer ({σ} : Set (alternatingGroup (Fin n)))).subtype
    exact hcA_prod.trans hmap.symm
  -- Find a common eigenvector w ≠ 0 for all ρ (cC c)
  let ops : List (Module.End K W) :=
    (Finset.univ : Finset F).toList.map fun c ↦ (ρ (cC c)).toLinearMap
  have hops_comm : ∀ f ∈ ops, ∀ g ∈ ops, f * g = g * f := by
    intro f hf g hg
    simp only [ops, List.mem_map, Finset.mem_toList, Finset.mem_univ, true_and] at hf hg
    rcases hf with ⟨c₁, rfl⟩; rcases hg with ⟨c₂, rfl⟩
    ext x
    change ρ (cC c₁) (ρ (cC c₂) x) = ρ (cC c₂) (ρ (cC c₁) x)
    have hmul : cC c₁ * cC c₂ = cC c₂ * cC c₁ := hcC_comm c₁ c₂
    simpa [map_mul] using congrArg (fun u ↦ ρ u x) hmul
  obtain ⟨w, hw0, hweig⟩ := exists_common_eigenvector_of_commute ops hops_comm
  have hex_lam : ∀ c : F, ∃ μ : K, ρ (cC c) w = μ • w := fun c ↦
    hweig (ρ (cC c)).toLinearMap (by
      simp only [ops, List.mem_map, Finset.mem_toList, Finset.mem_univ, true_and]; exact ⟨c, rfl⟩)
  let lamC : F → K := fun c ↦ Classical.choose (hex_lam c)
  have hlamC : ∀ c : F, ρ (cC c) w = lamC c • w := fun c ↦ Classical.choose_spec (hex_lam c)
  have hlamC_pow : ∀ (c : F) (k : ℕ), ρ ((cC c) ^ k) w = (lamC c) ^ k • w := fun c k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', map_mul, mul_apply_eq_comp, ih, map_smul, hlamC c, smul_smul, ← pow_succ]
  have hlamC_ord : ∀ c : F, (lamC c) ^ (L c) = 1 := fun c ↦ by
    have h1 := hlamC_pow c (L c)
    have hpow1 : (cC c) ^ (L c) = 1 := by
      apply Subtype.ext; apply Subtype.ext
      change c.1 ^ (L c) = 1
      rw [← hord_eq c]; exact pow_orderOf_eq_one c.1
    rw [hpow1, map_one] at h1
    change w = (lamC c) ^ (L c) • w at h1
    exact sub_eq_zero.mp ((smul_eq_zero.mp (by
      rw [sub_smul, ← h1, one_smul, sub_self])).resolve_right hw0)
  have hlamC_ne : ∀ c : F, lamC c ≠ 0 := fun c h0 ↦ zero_ne_one (by
    have h := hlamC_ord c; rwa [h0, zero_pow (Nat.ne_of_gt (hL_pos c))] at h)
  have hnoncomm_act : ∀ (e : F → ℕ),
      ρ (Finset.univ.noncommProd (fun c : F ↦ (cC c) ^ (e c))
        (fun c₁ _ c₂ _ _ ↦ (hcC_comm c₁ c₂).pow_pow (e c₁) (e c₂))) w =
      (∏ c : F, (lamC c) ^ (e c)) • w := by
    intro e
    have hgen : ∀ (S : Finset F)
        (hS : (S : Set F).Pairwise fun c₁ c₂ ↦ Commute ((cC c₁) ^ e c₁) ((cC c₂) ^ e c₂)),
        ρ (S.noncommProd (fun c : F ↦ (cC c) ^ (e c)) hS) w =
        (∏ c ∈ S, (lamC c) ^ (e c)) • w := by
      intro S
      induction S using Finset.cons_induction with
      | empty => intro _; simp [Finset.noncommProd_empty]
      | cons a s has ih =>
        intro hS
        rw [Finset.noncommProd_cons, map_mul, mul_apply_eq_comp,
          ih (hS.mono (Finset.coe_subset.mpr (Finset.subset_cons has))), map_smul,
          hlamC_pow a (e a), smul_smul, mul_comm, Finset.prod_cons]
    exact hgen Finset.univ _
  let lam : K := ∏ c : F, lamC c
  have hσw : ρ σC w = lam • w := by
    have h := hnoncomm_act (fun _ ↦ 1)
    simp only [pow_one] at h
    rw [← hσC_prod] at h
    exact h
  obtain ⟨hProd, hProd_sign, hProd_conj_σ, hProd_conj_inj⟩ :=
    exists_odd_cycle_unit_prod_hom hcyc hord_eq hσ_noncomm
  -- Eigenvalue action of conjAct t σ on v₀ when t = ⟨hProd a, _⟩
  let x₀ : conjClass (alternatingGroup (Fin n)) σ := ⟨σ, self_mem_conjClass σ⟩
  let v₀ : InducedYDModule K (alternatingGroup (Fin n)) σ ρ := InducedYDModule.single ρ x₀ w
  have hact_hProd : ∀ (a : ∀ c : F, (ZMod (L c))ˣ) (ha : hProd a ∈ alternatingGroup (Fin n)),
      MonoidAlgebra.single (conjAct (⟨hProd a, ha⟩ : alternatingGroup (Fin n)) σ) (1 : K) • v₀ =
        (∏ c : F, (lamC c) ^ (a c).1.val) • v₀ := by
    intro a ha
    let gC : Subgroup.centralizer ({σ} : Set (alternatingGroup (Fin n))) :=
      Finset.univ.noncommProd (fun c : F ↦ (cC c) ^ (a c).1.val)
        (fun c₁ _ c₂ _ _ ↦ (hcC_comm c₁ c₂).pow_pow _ _)
    have hgC_eq : (gC : alternatingGroup (Fin n)) =
        conjAct (⟨hProd a, ha⟩ : alternatingGroup (Fin n)) σ := by
      apply Subtype.ext
      change ((gC : alternatingGroup (Fin n)) : Perm (Fin n)) = conjAct (hProd a) σ.1
      rw [hProd_conj_σ a]
      have h1 := Finset.map_noncommProd Finset.univ (fun c : F ↦ (cC c) ^ (a c).1.val)
        (fun c₁ _ c₂ _ _ ↦ (hcC_comm c₁ c₂).pow_pow _ _)
        ((alternatingGroup (Fin n)).subtype.comp
          (Subgroup.centralizer ({σ} : Set (alternatingGroup (Fin n)))).subtype)
      simpa [gC, cC, cA] using h1
    rw [← hgC_eq, single_one_smul_single_self gC w, hnoncomm_act (fun c ↦ (a c).1.val)]
    exact (InducedYDModule.lsingle ρ x₀).map_smul _ w
  -- Branch 1 vs Branch 2 on d = orderOf lam
  set d := orderOf lam
  by_cases hd_case : ¬ (3 ∣ d ∧ ¬ 9 ∣ d)
  · -- Branch 1: use t = hProd (u2 ^ 2) ∈ A_n with conjAct t σ = σ ^ 4
    let u2 : ∀ c : F, (ZMod (L c))ˣ := fun c ↦
      ZMod.unitOfCoprime 2 (Nat.prime_two.coprime_iff_not_dvd.mpr (by
        rcases hL_odd c with ⟨r, hr⟩; omega))
    have ht_mem : hProd (u2 ^ 2) ∈ alternatingGroup (Fin n) := by
      rw [Perm.mem_alternatingGroup, map_pow, map_pow]
      rcases Int.units_eq_one_or (Perm.sign (hProd u2)) with h | h <;> simp [h]
    let t : alternatingGroup (Fin n) := ⟨hProd (u2 ^ 2), ht_mem⟩
    have ht_conj : conjAct t σ = σ ^ 4 := by
      apply Subtype.ext
      change conjAct (hProd (u2 ^ 2)) σ.1 = σ.1 ^ 4
      rw [hProd_conj_σ (u2 ^ 2)]
      conv_rhs => rw [hσ_noncomm]
      have hpow4 : (Finset.univ.noncommProd (fun c : F ↦ c.1)
          (fun c₁ _ c₂ _ _ ↦ Perm.cycleFactorsFinset_mem_commute' σ.1 c₁.2 c₂.2)) ^ 4 =
        Finset.univ.noncommProd (fun c : F ↦ c.1 ^ 4)
          (fun c₁ _ c₂ _ _ ↦ (Perm.cycleFactorsFinset_mem_commute' σ.1 c₁.2 c₂.2).pow_pow 4 4) := by
        have hgen : ∀ (S : Finset F)
            (hS : (S : Set F).Pairwise fun c₁ c₂ ↦ Commute c₁.1 c₂.1)
            (hS4 : (S : Set F).Pairwise fun c₁ c₂ ↦ Commute (c₁.1 ^ 4) (c₂.1 ^ 4)),
            (S.noncommProd (fun c : F ↦ c.1) hS) ^ 4 =
            S.noncommProd (fun c : F ↦ c.1 ^ 4) hS4 := by
          intro S; induction S using Finset.cons_induction with
          | empty => intro _ _; rw [Finset.noncommProd_empty, Finset.noncommProd_empty, one_pow]
          | cons c s hcs ih =>
            intro hS hS4
            rw [Finset.noncommProd_cons, Finset.noncommProd_cons]
            have hcm : Commute c.1 (s.noncommProd (fun c' : F ↦ c'.1)
                (hS.mono (Finset.coe_subset.mpr (Finset.subset_cons hcs)))) :=
              commute_noncommProd_right s _ _ _ fun c' _ ↦
                Perm.cycleFactorsFinset_mem_commute' σ.1 c.2 c'.2
            rw [hcm.mul_pow,
              ih (hS.mono (Finset.coe_subset.mpr (Finset.subset_cons hcs)))
                (hS4.mono (Finset.coe_subset.mpr (Finset.subset_cons hcs)))]
        exact hgen Finset.univ _ _
      rw [hpow4]
      refine Finset.noncommProd_congr rfl (fun c _ ↦ ?_) _
      rw [pow_eq_pow_iff_modEq, hord_eq c, ← ZMod.natCast_eq_natCast_iff]
      simp [u2, sq]; norm_num
    exact not_finite_inducedYD_of_odd_pow4_conj hodd ht_conj ρ hw0 hσw hd_case
  · -- Branch 2: 3 ∣ d ∧ ¬ 9 ∣ d
    push Not at hd_case
    obtain ⟨h3d, h9d⟩ := hd_case
    have hlam_ord : ∀ c : F, orderOf (lamC c) ∣ L c := fun c ↦
      orderOf_dvd_of_pow_eq_one (hlamC_ord c)
    set dC : F → ℕ := fun c ↦ orderOf (lamC c)
    set D : ℕ := Finset.univ.lcm dC
    have hdC_pos : ∀ c : F, 0 < dC c := fun c ↦ by
      have h1 : 0 < L c := hL_pos c
      exact Nat.pos_of_dvd_of_pos (hlam_ord c) h1
    have hD_pos : 0 < D := by
      have hne : D ≠ 0 := by
        dsimp only [D]
        rw [Ne, Finset.lcm_eq_zero_iff]; push Not
        intro c _; exact Nat.ne_of_gt (hdC_pos c)
      omega
    have hD_dvd_ord : D ∣ orderOf σ := Finset.lcm_dvd fun c _ ↦
      dvd_trans (hlam_ord c) (hL_dvd_ord c)
    have hD_odd : Odd D := hodd.of_dvd_nat hD_dvd_ord
    have hlam_D : lam ^ D = 1 := by
      rw [show lam = ∏ c : F, lamC c from rfl, ← Finset.prod_pow]
      refine Finset.prod_eq_one fun c _ ↦ ?_
      exact orderOf_dvd_iff_pow_eq_one.mp (Finset.dvd_lcm (Finset.mem_univ c))
    have hd_dvd_D : d ∣ D := orderOf_dvd_of_pow_eq_one hlam_D
    have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_dvd_D hD_pos
    set q3D := ordProj[3] D
    set D' := ordCompl[3] D
    have hq3D_mul : q3D * D' = D := Nat.ordProj_mul_ordCompl_eq_self D 3
    have hcop_q3D : Nat.Coprime q3D D' :=
      (Nat.coprime_ordCompl Nat.prime_three (Nat.ne_of_gt hD_pos)).pow_left _
    -- Key fact: lam ^ D' has order EXACTLY 3!
    have hord_lamD' : orderOf (lam ^ D') = 3 := by
      have hD'_pos : 0 < D' := Nat.ordCompl_pos 3 (Nat.ne_of_gt hD_pos)
      have hd_fac3 : d.factorization 3 = 1 := by
        have hge : 1 ≤ d.factorization 3 :=
          (Nat.prime_three.pow_dvd_iff_le_factorization
            (Nat.ne_of_gt hd_pos)).mp (by simpa using h3d)
        have hlt : ¬ 2 ≤ d.factorization 3 := fun h2 ↦
          h9d ((Nat.prime_three.pow_dvd_iff_le_factorization (Nat.ne_of_gt hd_pos)).mpr h2)
        omega
      have hd_split : 3 * ordCompl[3] d = d := by
        have h := Nat.ordProj_mul_ordCompl_eq_self d 3
        change 3 ^ d.factorization 3 * ordCompl[3] d = d at h
        simpa [hd_fac3] using h
      have hd'_dvd_D' : ordCompl[3] d ∣ D' := Nat.ordCompl_dvd_ordCompl_of_dvd hd_dvd_D 3
      have hcop3D' : Nat.Coprime 3 D' := Nat.coprime_ordCompl Nat.prime_three (Nat.ne_of_gt hD_pos)
      have hgcd : Nat.gcd d D' = ordCompl[3] d := by
        calc Nat.gcd d D' = Nat.gcd (3 * ordCompl[3] d) D' := by rw [hd_split]
          _ = Nat.gcd (ordCompl[3] d) D' := hcop3D'.gcd_mul_left_cancel _
          _ = ordCompl[3] d := Nat.gcd_eq_left hd'_dvd_D'
      have hd'_pos : 0 < ordCompl[3] d := Nat.ordCompl_pos 3 (Nat.ne_of_gt hd_pos)
      have hdiv : d / ordCompl[3] d = 3 := by
        calc d / ordCompl[3] d = (3 * ordCompl[3] d) / ordCompl[3] d := by rw [hd_split]
          _ = 3 := Nat.mul_div_cancel 3 hd'_pos
      rw [orderOf_pow' lam (Nat.ne_of_gt hD'_pos), hgcd, hdiv]
    have hlamD'_ne1 : lam ^ D' ≠ 1 := fun h ↦ by
      have := orderOf_eq_one_iff.mpr h; omega
    have hlamD'_sq_ne1 : (lam ^ D') ^ 2 ≠ 1 := fun h ↦ by
      have hdvd : 3 ∣ 2 := hord_lamD' ▸ orderOf_dvd_of_pow_eq_one h
      omega
    have hlamD'_cube : (lam ^ D') ^ 3 = 1 := by
      rw [← hord_lamD']; exact pow_orderOf_eq_one _
    -- Also for each c : F, ((lamC c) ^ D') ^ (ordProj[3] (L c)) = 1
    have hlamCD'_ord : ∀ c : F, ((lamC c) ^ D') ^ (ordProj[3] (L c)) = 1 := by
      intro c
      rw [← pow_mul, ← orderOf_dvd_iff_pow_eq_one]
      have hdvd1 : ordProj[3] (dC c) ∣ ordProj[3] (L c) :=
        Nat.ordProj_dvd_ordProj_of_dvd (Nat.ne_of_gt (hL_pos c)) (hlam_ord c) 3
      have hdvd2 : ordCompl[3] (dC c) ∣ D' :=
        Nat.ordCompl_dvd_ordCompl_of_dvd (Finset.dvd_lcm (Finset.mem_univ c)) 3
      have hsplit := Nat.ordProj_mul_ordCompl_eq_self (dC c) 3
      change dC c ∣ D' * ordProj[3] (L c)
      rw [← hsplit, mul_comm D']
      exact mul_dvd_mul hdvd1 hdvd2
    have hlamCD'_mod : ∀ (c : F) {a b : ℕ}, a ≡ b [MOD ordProj[3] (L c)] →
        ((lamC c) ^ D') ^ a = ((lamC c) ^ D') ^ b := by
      intro c a b hab
      have hrem : ∀ k : ℕ, ((lamC c) ^ D') ^ k = ((lamC c) ^ D') ^ (k % ordProj[3] (L c)) := by
        intro k
        conv_lhs =>
          rw [← Nat.div_add_mod k (ordProj[3] (L c)), pow_add, pow_mul, hlamCD'_ord c,
            one_pow, one_mul]
      rw [hrem a, hrem b, hab]
    -- Case split: Case I vs Case II
    by_cases hCaseI : ∃ (c₀ : F) (p : ℕ), p.Prime ∧ 5 ≤ p ∧ Odd ((L c₀).factorization p)
    · exact not_finite_inducedYD_of_odd_nonreal_caseI hodd hnonreal ρ hw0 lamC hlamC_ord
        hlamC_ne hProd hProd_sign hProd_conj_σ hProd_conj_inj hact_hProd hL_odd hL_pos
        hL_dvd_ord hord_eq hσ_noncomm h3d hd_dvd_D hD_pos hD_dvd_ord hord_lamD' hlamCD'_mod hCaseI
    · -- CASE II: ∀ c ∈ F, ∀ p ≥ 5 prime, Even ((L c).factorization p)
      push Not at hCaseI
      have heven_all : ∀ (c : F) (p : ℕ), p.Prime → 5 ≤ p → Even ((L c).factorization p) :=
        hCaseI
      have _ : ∀ c : σ.1.cycleFactorsFinset, NeZero c.1.support.card :=
        fun c ↦ ⟨Nat.ne_of_gt (hL_pos c)⟩
      exact not_finite_inducedYD_of_odd_nonreal_caseII hn hσ hnonreal ρ hw0 lamC hlamC_ord
        hlamC_ne hProd hProd_sign hProd_conj_inj hact_hProd hL_odd hL_ge3 hL_pos hord_eq
        hσ_noncomm hD_pos hcop_q3D hord_lamD' hlamCD'_mod heven_all

end

end NicholsAlgebra
