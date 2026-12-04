module

public import PaperLib.GroupTheory.Formation.SecondMaximal

import PaperLib.GroupTheory.Finite.Carter
import PaperLib.Meta.Megatheorem
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple

/-!
# Nilpotent Sylow-Normalizers and Unconditional Normal-Core Solvability Criteria

This module develops the Bianchi–Gillio Berta Mauri–Hauck nilpotent Sylow-normalizer theorems and
their application to the unconditional Wang / Miao–Zhou–Gao–Liu normal-core solvability criteria
for second maximal and strictly second maximal subgroups:

1. **Solvable Bianchi–Gillio Berta Mauri–Hauck theorem (under standard Lean axioms)**: every finite
   solvable group $G$
   whose Sylow $p$-normalizers $N_G(P)$ are nilpotent for all prime divisors $p \mid |G|$ and all
   $P \in \mathrm{Syl}_p(G)$ is nilpotent
   (`PaperLib.Group.IsSolvable.isNilpotent_of_forall_prime_dvd_sylow_normalizer_isNilpotent`).
2. **Canonical Bianchi–Gillio Berta Mauri–Hauck megatheorem**: removing the solvability assumption
   on finite groups (`PaperLib.Group.isNilpotent_of_forall_prime_dvd_sylow_normalizer_isNilpotent`)
   and its `@[megatheorem_corollary]` equivalence
   (`PaperLib.Group.isNilpotent_iff_forall_prime_dvd_sylow_normalizer_isNilpotent`).
3. **Unconditional normal-core solvability criteria** (`@[megatheorem_corollary]`): combining the
   minimal-counterexample Frattini reduction in `PaperLib.GroupTheory.Formation.SecondMaximal`
   with `PaperLib.Group.isNilpotent_of_forall_prime_dvd_sylow_normalizer_isNilpotent` establishes
   that a finite group $G$ is solvable if and only if it satisfies
   `Subgroup.HasStrictlySecondMaximalCoreIncrease G`, and if and only if it satisfies
   `Subgroup.HasSecondMaximalCoreIncrease G`.
4. **Sharpness counterexamples (under standard Lean axioms) and witnesses**: on $\mathrm{Sym}(3)$,
   restricting the nilpotent Sylow-normalizer hypothesis to the single prime divisor $p = 2$ fails
   to force nilpotency, as witnessed by
   `Equiv.Perm.exists_prime_dvd_sylow_normalizer_isNilpotent_and_not_isNilpotent_fin_three` (under
   `namespace PaperLib`), and on $A_5$, both normal-core increase properties fail under standard
   Lean axioms
   (`PaperLib.alternatingGroup.not_hasStrictlySecondMaximalCoreIncrease_fin_five`,
   `PaperLib.alternatingGroup.not_hasSecondMaximalCoreIncrease_fin_five`).

## Main declarations

- `PaperLib.Group.IsSolvable.isNilpotent_of_forall_prime_dvd_sylow_normalizer_isNilpotent`,
  `PaperLib.Group.IsSolvable.isNilpotent_iff_forall_prime_dvd_sylow_normalizer_isNilpotent`:
  standard Lean axioms nilpotent Sylow-normalizer theorem and equivalence for finite solvable
  groups.
- `PaperLib.Group.isNilpotent_of_forall_prime_dvd_sylow_normalizer_isNilpotent`: canonical
  Bianchi–Gillio Berta Mauri–Hauck `megatheorem` for finite groups, with `@[megatheorem_corollary]`
  equivalence `PaperLib.Group.isNilpotent_iff_forall_prime_dvd_sylow_normalizer_isNilpotent`.
- `PaperLib.Subgroup.isSolvable_of_hasStrictlySecondMaximalCoreIncrease`,
  `PaperLib.Subgroup.strictlySecondMaximalCoreSolvableConverse`,
  `PaperLib.Subgroup.isSolvable_of_hasSecondMaximalCoreIncrease`,
  `PaperLib.Subgroup.secondMaximalCoreSolvableConverse`,
  `PaperLib.Subgroup.isSolvable_iff_hasStrictlySecondMaximalCoreIncrease`,
  `PaperLib.Subgroup.isSolvable_iff_hasSecondMaximalCoreIncrease`: `@[megatheorem_corollary]`
  unconditional normal-core solvability criteria for finite groups.
- `PaperLib.Equiv.Perm.two_dvd_and_sylow_two_normalizer_isNilpotent_fin_three`,
  `PaperLib.Equiv.Perm.exists_prime_dvd_sylow_normalizer_isNilpotent_and_not_isNilpotent_fin_three`,
  `PaperLib.alternatingGroup.not_hasStrictlySecondMaximalCoreIncrease_fin_five`,
  `PaperLib.alternatingGroup.not_hasSecondMaximalCoreIncrease_fin_five`: unmarked sharpness (under
  standard Lean axioms) counterexamples and witnesses.
-/

public section

open scoped Pointwise

namespace PaperLib

/-! ### 1. solvable Bianchi–Gillio Berta Mauri–Hauck theorem (under standard Lean axioms)-/

section SolvableSylowNormalizer

universe u

private lemma map_isNilpotent {G Q : Type*} [Group G] [Group Q] (H : Subgroup G)
    [Group.IsNilpotent H] (f : G →* Q) : Group.IsNilpotent ↥(H.map f) :=
  Group.nilpotent_of_surjective
    ((f.comp H.subtype).codRestrict (H.map f) fun x ↦ Subgroup.mem_map_of_mem f x.2)
    fun ⟨_, g, hg, rfl⟩ ↦ ⟨⟨g, hg⟩, rfl⟩

private lemma normalizer_map_mk'_sylow {G : Type*} [Group G] [Finite G]
    (M : Subgroup G) [M.Normal] {p : ℕ} [Fact p.Prime] (P : Sylow p G) :
    Subgroup.normalizer (((P : Subgroup G).map (QuotientGroup.mk' M)) : Set (G ⧸ M)) =
      (Subgroup.normalizer ((P : Subgroup G) : Set G)).map (QuotientGroup.mk' M) := by
  let π := QuotientGroup.mk' M
  have hπ : Function.Surjective π := QuotientGroup.mk'_surjective M
  refine le_antisymm (fun gbar hgbar ↦ ?_) (Subgroup.le_normalizer_map π)
  obtain ⟨g, rfl⟩ := hπ gbar
  let K : Subgroup G := (P : Subgroup G) ⊔ M
  have hcomap_K : ((P : Subgroup G).map π).comap π = K := by
    change ((P : Subgroup G).map π).comap π = (P : Subgroup G) ⊔ M
    rw [Subgroup.comap_map_eq, QuotientGroup.ker_mk']
  have hg_K : g ∈ Subgroup.normalizer (K : Set G) := by
    have hg_c : g ∈ (Subgroup.normalizer (((P : Subgroup G).map π) : Set (G ⧸ M))).comap π := hgbar
    rwa [Subgroup.comap_normalizer_eq_of_surjective ((P : Subgroup G).map π) hπ, hcomap_K] at hg_c
  let Q : Sylow p G := g⁻¹ • P
  have hPK : (P : Subgroup G) ≤ K := le_sup_left
  have hQK : (Q : Subgroup G) ≤ K := by
    rintro _ ⟨x, hx, rfl⟩
    change g⁻¹ * x * (g⁻¹)⁻¹ ∈ K
    have hx' : g * (g⁻¹ * x * (g⁻¹)⁻¹) * g⁻¹ = x := by group
    exact (Subgroup.mem_normalizer_iff.mp hg_K _).mpr (hx'.symm ▸ hPK hx)
  obtain ⟨k, hk⟩ := MulAction.exists_smul_eq K (Q.subtype hQK) (P.subtype hPK)
  have hk_sub : MulAut.conj k • (Q : Subgroup G).subgroupOf K = (P : Subgroup G).subgroupOf K :=
    congrArg (fun S : Sylow p K ↦ (S : Subgroup K)) hk
  have hk_map := congrArg (Subgroup.map K.subtype)
    ((Subgroup.conj_smul_subgroupOf hQK k).symm.trans hk_sub)
  rw [Subgroup.map_subgroupOf_eq_of_le (Subgroup.conj_smul_le_of_le hQK k),
    Subgroup.map_subgroupOf_eq_of_le hPK] at hk_map
  have hconj : MulAut.conj ((k : G) * g⁻¹) • (P : Subgroup G) = (P : Subgroup G) := by
    rw [map_mul, mul_smul]
    exact hk_map
  let NP : Subgroup G := Subgroup.normalizer ((P : Subgroup G) : Set G)
  have hkg_NP : (k : G) * g⁻¹ ∈ NP := Subgroup.mem_normalizer_iff_map_conj_eq.mpr hconj
  have hgk_NP : g * (k : G)⁻¹ ∈ NP := by simpa [mul_inv_rev] using NP.inv_mem hkg_NP
  have hk_sup : (k : G) ∈ NP ⊔ M :=
    (sup_le (Subgroup.le_normalizer.trans le_sup_left) le_sup_right : K ≤ NP ⊔ M) k.2
  have hg_eq : g = g * (k : G)⁻¹ * (k : G) := by group
  have hg_sup : g ∈ NP ⊔ M :=
    hg_eq ▸ (NP ⊔ M).mul_mem (Subgroup.mem_sup_left hgk_NP) hk_sup
  have hmap_M : M.map π = ⊥ := (Subgroup.map_eq_bot_iff M).mpr (QuotientGroup.ker_mk' M).ge
  have hmap_sup : (NP ⊔ M).map π = NP.map π := by rw [Subgroup.map_sup, hmap_M, sup_bot_eq]
  change π g ∈ NP.map π
  rw [← hmap_sup]
  exact Subgroup.mem_map_of_mem π hg_sup

private theorem isNilpotent_of_isSolvable_sylow_normalizer_aux :
    ∀ (n : ℕ) {G : Type u} [Group G] [Finite G] [Group.IsSolvable G],
      Nat.card G = n →
      (∀ (p : ℕ) [Fact p.Prime], p ∣ Nat.card G →
        ∀ P : Sylow p G, Group.IsNilpotent ↥(Subgroup.normalizer ((P : Subgroup G) : Set G))) →
      Group.IsNilpotent G := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro G _ _ _ hcard h
    by_cases hnt : Nontrivial G
    · obtain ⟨M, hM_min, -⟩ :=
        Subgroup.exists_isMinimalNormal_le_of_normal_ne_bot (N := (⊤ : Subgroup G))
          Subgroup.normal_top top_ne_bot
      have hM_norm : M.Normal := hM_min.normal
      obtain ⟨-, q, hq_prime, hMq, -⟩ := hM_min.exists_prime_isPGroup_exponent_of_isSolvable
      have hq_fact : Fact q.Prime := ⟨hq_prime⟩
      obtain ⟨k, hk⟩ := hMq.exists_card_eq
      have hM_gt : 1 < Nat.card M := M.one_lt_card_iff_ne_bot.mpr hM_min.ne_bot
      have hk_ne : k ≠ 0 := by
        rintro rfl
        rw [pow_zero] at hk
        omega
      have hq_dvd_G : q ∣ Nat.card G :=
        (hk ▸ dvd_pow_self q hk_ne).trans M.card_subgroup_dvd_card
      let π := QuotientGroup.mk' M
      have hπ : Function.Surjective π := QuotientGroup.mk'_surjective M
      have hcard_lt : Nat.card (G ⧸ M) < n := by
        rw [← hcard, ← M.card_mul_index, M.index_eq_card]
        exact lt_mul_of_one_lt_left Nat.card_pos hM_gt
      have hquot_nil : Group.IsNilpotent (G ⧸ M) := by
        refine ih (Nat.card (G ⧸ M)) hcard_lt rfl fun p hp_fact hp_dvd Qbar ↦ ?_
        have hp_dvd_G : p ∣ Nat.card G := by
          rw [Subgroup.card_eq_card_quotient_mul_card_subgroup M]
          exact dvd_mul_of_dvd_left hp_dvd (Nat.card M)
        obtain ⟨P, rfl⟩ := Sylow.mapSurjective_surjective hπ p Qbar
        rw [P.coe_mapSurjective hπ, normalizer_map_mk'_sylow M P]
        have hNP_nil : Group.IsNilpotent ↥(Subgroup.normalizer ((P : Subgroup G) : Set G)) :=
          h p hp_dvd_G P
        exact map_isNilpotent (Subgroup.normalizer ((P : Subgroup G) : Set G)) π
      let Q : Sylow q G := default
      let NQ : Subgroup G := Subgroup.normalizer ((Q : Subgroup G) : Set G)
      have hM_le_NQ : M ≤ NQ := (hMq.le_sylow_of_normal Q).trans Subgroup.le_normalizer
      have hcomap_NQ : (NQ.map π).comap π = NQ := by
        rw [Subgroup.comap_map_eq, QuotientGroup.ker_mk', sup_eq_left.mpr hM_le_NQ]
      have hnorm_NQ_q : Subgroup.normalizer ((NQ.map π) : Set (G ⧸ M)) = NQ.map π :=
        Subgroup.comap_injective hπ <| by
          rw [Subgroup.comap_normalizer_eq_of_surjective (NQ.map π) hπ, hcomap_NQ]
          exact Q.normalizer_normalizer
      have hNQ_map_top : NQ.map π = ⊤ := Subgroup.normalizer_eq_self_iff_eq_top.mp hnorm_NQ_q
      have hNQ_top : NQ = ⊤ := by
        rw [← hcomap_NQ, hNQ_map_top, Subgroup.comap_top]
      have hNQ_nil : Group.IsNilpotent ↥NQ := h q hq_dvd_G Q
      exact Group.isNilpotent_top.mp (hNQ_top ▸ hNQ_nil)
    · rw [not_nontrivial_iff_subsingleton] at hnt
      infer_instance

/-- **Bianchi–Gillio Berta Mauri–Hauck Solvable Sylow-Normalizer Theorem**: a finite solvable
group $G$ whose Sylow $p$-normalizers $N_G(P)$ are nilpotent for every prime divisor $p \mid |G|$
and every $P \in \mathrm{Syl}_p(G)$ is nilpotent. -/
theorem Group.IsSolvable.isNilpotent_of_forall_prime_dvd_sylow_normalizer_isNilpotent
    {G : Type u} [Group G] [Finite G] [Group.IsSolvable G]
    (h : ∀ (p : ℕ) [Fact p.Prime], p ∣ Nat.card G →
      ∀ P : Sylow p G, Group.IsNilpotent ↥(Subgroup.normalizer ((P : Subgroup G) : Set G))) :
    Group.IsNilpotent G :=
  isNilpotent_of_isSolvable_sylow_normalizer_aux (Nat.card G) rfl h

/-- A finite solvable group $G$ is nilpotent if and only if for every prime divisor $p \mid |G|$
and every Sylow $p$-subgroup $P \in \mathrm{Syl}_p(G)$, the normalizer $N_G(P)$ is nilpotent. -/
theorem Group.IsSolvable.isNilpotent_iff_forall_prime_dvd_sylow_normalizer_isNilpotent
    {G : Type u} [Group G] [Finite G] [Group.IsSolvable G] :
    Group.IsNilpotent G ↔
      ∀ (p : ℕ) [Fact p.Prime], p ∣ Nat.card G →
        ∀ P : Sylow p G, Group.IsNilpotent ↥(Subgroup.normalizer ((P : Subgroup G) : Set G)) :=
  ⟨fun _ _ _ _ _ ↦ inferInstance,
    Group.IsSolvable.isNilpotent_of_forall_prime_dvd_sylow_normalizer_isNilpotent⟩

end SolvableSylowNormalizer

/-! ### 2. Canonical Bianchi–Gillio Berta Mauri–Hauck megatheorem -/

section BianchiGillioHauckMegatheorem

universe u

/-- **Bianchi–Gillio Berta Mauri–Hauck Nilpotent Sylow-Normalizer Theorem**: a finite group $G$
whose Sylow $p$-normalizers $N_G(P)$ are nilpotent for every prime divisor $p \mid |G|$ and
every $P \in \mathrm{Syl}_p(G)$ is nilpotent.

Reference: M. Bianchi, A. Gillio Berta Mauri, and P. Hauck, *On finite groups with nilpotent
Sylow-normalizers*, Arch. Math. (Basel) **47** (1986), 193–197, Theorem 2. -/
megatheorem Group.isNilpotent_of_forall_prime_dvd_sylow_normalizer_isNilpotent
    {G : Type u} [Group G] [Finite G]
    (h : ∀ (p : ℕ) [Fact p.Prime], p ∣ Nat.card G →
      ∀ P : Sylow p G, Group.IsNilpotent ↥(Subgroup.normalizer ((P : Subgroup G) : Set G))) :
    Group.IsNilpotent G

/-- A finite group $G$ is nilpotent if and only if for every prime divisor $p \mid |G|$ and every
Sylow $p$-subgroup $P \in \mathrm{Syl}_p(G)$, the normalizer $N_G(P)$ is nilpotent. -/
@[megatheorem_corollary]
theorem Group.isNilpotent_iff_forall_prime_dvd_sylow_normalizer_isNilpotent
    {G : Type u} [Group G] [Finite G] :
    Group.IsNilpotent G ↔
      ∀ (p : ℕ) [Fact p.Prime], p ∣ Nat.card G →
        ∀ P : Sylow p G, Group.IsNilpotent ↥(Subgroup.normalizer ((P : Subgroup G) : Set G)) :=
  ⟨fun _ _ _ _ _ ↦ inferInstance,
    Group.isNilpotent_of_forall_prime_dvd_sylow_normalizer_isNilpotent⟩

end BianchiGillioHauckMegatheorem

/-! ### 3. Unconditional normal-core solvability criteria -/

section UnconditionalCoreSolvability

universe u

private lemma sylow_normalizer_isNilpotent_of_hasStrictlySecondMaximalCoreIncrease
    {G : Type u} [Group G] [Finite G] (h : Subgroup.HasStrictlySecondMaximalCoreIncrease G)
    {L : Subgroup G} (hL_min : PaperLib.Subgroup.IsMinimalNormal L) (hL_ns : ¬ Group.IsSolvable L)
    (huniq : ∀ N : Subgroup G, N.Normal → N ≠ ⊥ → L ≤ N)
    (p : ℕ) [Fact p.Prime] (hp_dvd : p ∣ Nat.card L) (P : Sylow p L) :
    Group.IsNilpotent ↥(Subgroup.normalizer ((P : Subgroup L) : Set L)) := by
  have hL_norm : L.Normal := hL_min.normal
  let P_G : Subgroup G := (P : Subgroup L).map L.subtype
  have hfrat : Subgroup.normalizer (P_G : Set G) ⊔ L = ⊤ := Sylow.normalizer_sup_eq_top P
  have hne_top : Subgroup.normalizer (P_G : Set G) ≠ ⊤ := fun htop ↦ hL_ns <| by
    have hPG_norm : P_G.Normal := Subgroup.normalizer_eq_top_iff.mp htop
    have hPG_ne_bot : P_G ≠ ⊥ :=
      (Subgroup.map_eq_bot_iff_of_injective (P : Subgroup L) L.subtype_injective).not.mpr
        (P.ne_bot_of_dvd_card hp_dvd)
    have hPG_eq_L : P_G = L :=
      (hL_min.eq_bot_or_eq_self hPG_norm (Subgroup.map_subtype_le _)).resolve_left hPG_ne_bot
    have hL_p : IsPGroup p L := hPG_eq_L ▸ P.isPGroup.map L.subtype
    have hL_nil : Group.IsNilpotent L := hL_p.isNilpotent
    infer_instance
  obtain ⟨M, hM, hN_le_M⟩ :=
    (eq_top_or_exists_le_coatom (Subgroup.normalizer (P_G : Set G))).resolve_left hne_top
  have hLM : ¬ L ≤ M := fun hle ↦ hM.1 (top_unique (hfrat ▸ sup_le hN_le_M hle))
  have hinf_nil : Group.IsNilpotent ↥(L ⊓ M) :=
    Subgroup.isNilpotent_inf_of_hasStrictlySecondMaximalCoreIncrease h huniq hM hLM
  let ι : ↥(Subgroup.normalizer ((P : Subgroup L) : Set L)) →* ↥(L ⊓ M) :=
    { toFun := fun x ↦ ⟨x.1.1, x.1.2,
        hN_le_M (Subgroup.le_normalizer_map L.subtype (Subgroup.mem_map_of_mem L.subtype x.2))⟩
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl }
  have hι_inj : Function.Injective ι := fun _ _ hxy ↦
    Subtype.ext (Subtype.ext (congrArg (fun z : ↥(L ⊓ M) ↦ z.1) hxy))
  exact (Group.isNilpotent_congr (MonoidHom.ofInjective hι_inj)).mpr inferInstance

@[megatheorem_corollary]
private theorem isSolvable_of_hasStrictlySecondMaximalCoreIncrease_aux :
    ∀ (n : ℕ) {G : Type u} [Group G] [Finite G],
      Nat.card G = n → Subgroup.HasStrictlySecondMaximalCoreIncrease G → Group.IsSolvable G := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro G _ _ hcard h
    by_contra hns
    have hquot : ∀ (N : Subgroup G) [N.Normal], N ≠ ⊥ → Group.IsSolvable (G ⧸ N) := by
      intro N hN_norm hNne
      have hcard_lt : Nat.card (G ⧸ N) < n := by
        rw [← hcard, ← N.card_mul_index, N.index_eq_card]
        exact lt_mul_of_one_lt_left Nat.card_pos (N.one_lt_card_iff_ne_bot.mpr hNne)
      exact ih (Nat.card (G ⧸ N)) hcard_lt rfl (h.quotient N)
    obtain ⟨L, hL_min, hL_ns, huniq, -⟩ :=
      Subgroup.exists_unique_isMinimalNormal_not_isSolvable_of_forall_isSolvable_quotient hns hquot
    have hL_nil : Group.IsNilpotent L :=
      Group.isNilpotent_of_forall_prime_dvd_sylow_normalizer_isNilpotent fun p _ hp_dvd P ↦
        sylow_normalizer_isNilpotent_of_hasStrictlySecondMaximalCoreIncrease h hL_min hL_ns huniq p
          hp_dvd P
    exact hL_ns inferInstance

/-- **Miao–Zhou–Gao–Liu Strictly Second Maximal Normal-Core Solvability Theorem**: every finite
group $G$ satisfying `Subgroup.HasStrictlySecondMaximalCoreIncrease G` is solvable. -/
@[megatheorem_corollary]
theorem Subgroup.isSolvable_of_hasStrictlySecondMaximalCoreIncrease
    {G : Type u} [Group G] [Finite G]
    (h : Subgroup.HasStrictlySecondMaximalCoreIncrease G) :
    Group.IsSolvable G :=
  isSolvable_of_hasStrictlySecondMaximalCoreIncrease_aux (Nat.card G) rfl h

/-- Unconditional discharge of `Subgroup.StrictlySecondMaximalCoreSolvableConverse` for every
finite group $G$. -/
@[megatheorem_corollary]
theorem Subgroup.strictlySecondMaximalCoreSolvableConverse
    (G : Type u) [Group G] [Finite G] :
    Subgroup.StrictlySecondMaximalCoreSolvableConverse G :=
  Subgroup.strictlySecondMaximalCoreSolvableConverse_iff.mpr
    Subgroup.isSolvable_of_hasStrictlySecondMaximalCoreIncrease

/-- **Wang's Second Maximal Normal-Core Solvability Theorem**: every finite group $G$ satisfying
`Subgroup.HasSecondMaximalCoreIncrease G` is solvable. -/
@[megatheorem_corollary]
theorem Subgroup.isSolvable_of_hasSecondMaximalCoreIncrease
    {G : Type u} [Group G] [Finite G]
    (h : Subgroup.HasSecondMaximalCoreIncrease G) :
    Group.IsSolvable G :=
  Subgroup.isSolvable_of_hasStrictlySecondMaximalCoreIncrease
    h.hasStrictlySecondMaximalCoreIncrease

/-- Unconditional discharge of `Subgroup.SecondMaximalCoreSolvableConverse` for every finite
group $G$. -/
@[megatheorem_corollary]
theorem Subgroup.secondMaximalCoreSolvableConverse
    (G : Type u) [Group G] [Finite G] :
    Subgroup.SecondMaximalCoreSolvableConverse G :=
  (Subgroup.strictlySecondMaximalCoreSolvableConverse G).secondMaximalCoreSolvableConverse

/-- A finite group $G$ is solvable if and only if every strictly second maximal subgroup of $G$
admits a maximal overgroup with strictly larger normal core
(`Subgroup.HasStrictlySecondMaximalCoreIncrease G`). -/
@[megatheorem_corollary]
theorem Subgroup.isSolvable_iff_hasStrictlySecondMaximalCoreIncrease
    {G : Type u} [Group G] [Finite G] :
    Group.IsSolvable G ↔ Subgroup.HasStrictlySecondMaximalCoreIncrease G :=
  Subgroup.isSolvable_iff_hasStrictlySecondMaximalCoreIncrease_of_converse
    (Subgroup.strictlySecondMaximalCoreSolvableConverse G)

/-- A finite group $G$ is solvable if and only if every second maximal subgroup of $G$ admits a
maximal overgroup with strictly larger normal core (`Subgroup.HasSecondMaximalCoreIncrease G`). -/
@[megatheorem_corollary]
theorem Subgroup.isSolvable_iff_hasSecondMaximalCoreIncrease
    {G : Type u} [Group G] [Finite G] :
    Group.IsSolvable G ↔ Subgroup.HasSecondMaximalCoreIncrease G :=
  Subgroup.isSolvable_iff_hasSecondMaximalCoreIncrease_of_converse
    (Subgroup.secondMaximalCoreSolvableConverse G)

end UnconditionalCoreSolvability

/-! ### 4. Sharpness counterexamples (under standard Lean axioms) and witnesses -/

section SharpnessWitnesses

/-- In $\mathrm{Sym}(3)$, $2$ divides $|\mathrm{Sym}(3)| = 6$ and every Sylow $2$-subgroup
$P \in \mathrm{Syl}_2(\mathrm{Sym}(3))$ has nilpotent normalizer $N_{\mathrm{Sym}(3)}(P) = P$, yet
$\mathrm{Sym}(3)$ is not nilpotent. -/
theorem Equiv.Perm.two_dvd_and_sylow_two_normalizer_isNilpotent_fin_three :
    2 ∣ Nat.card (Equiv.Perm (Fin 3)) ∧
      (∀ P : Sylow 2 (Equiv.Perm (Fin 3)),
        Group.IsNilpotent
          ↥(Subgroup.normalizer
            ((P : Subgroup (Equiv.Perm (Fin 3))) : Set (Equiv.Perm (Fin 3))))) ∧
      ¬ Group.IsNilpotent (Equiv.Perm (Fin 3)) := by
  let S3 := Equiv.Perm (Fin 3)
  have hcardS3 : Nat.card S3 = 6 := by
    rw [Nat.card_perm, Nat.card_fin]
    rfl
  refine ⟨by rw [hcardS3]; decide, fun P ↦ ?_, fun hnil ↦
    Subgroup.not_isCarterSubgroup_top_perm_fin_three.2 (Subgroup.isCarterSubgroup_top_iff.mpr hnil)⟩
  let H : Subgroup S3 := Subgroup.zpowers (Equiv.swap (0 : Fin 3) 1)
  have hC : H.IsCarterSubgroup := Subgroup.isCarterSubgroup_zpowers_swap_zero_one_fin_three
  have h2 : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hord : orderOf (Equiv.swap (0 : Fin 3) 1) = 2 :=
    orderOf_eq_prime (by decide) (by decide)
  have hcardH : Nat.card H = 2 ^ (Nat.card S3).factorization 2 := by
    have h6 : (6 : ℕ) = 2 * 3 := rfl
    rw [Nat.card_zpowers, hord, hcardS3, h6, Nat.factorization_mul (by decide) (by decide)]
    simp [Nat.prime_two, Nat.prime_three]
  let P₀ : Sylow 2 S3 := Sylow.ofCard H hcardH
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq S3 P₀ P
  have hP_eq : (P : Subgroup S3) = MulAut.conj g • H := by
    rw [← hg, Sylow.coe_subgroup_smul, Sylow.coe_ofCard]
  have hP_carter : (P : Subgroup S3).IsCarterSubgroup := hP_eq ▸ hC.conj_smul g
  rw [hP_carter.normalizer_eq]
  exact hP_carter.isNilpotent

/-- Hypothesis-sharpness counterexample for
`PaperLib.Group.IsSolvable.isNilpotent_of_forall_prime_dvd_sylow_normalizer_isNilpotent` and
`PaperLib.Group.isNilpotent_of_forall_prime_dvd_sylow_normalizer_isNilpotent`: in the finite
solvable group $\mathrm{Sym}(3)$, there exists a prime divisor $p \mid |\mathrm{Sym}(3)|$
(namely $p = 2$) for which every Sylow $p$-subgroup has nilpotent normalizer, yet
$\mathrm{Sym}(3)$ is not nilpotent. -/
theorem Equiv.Perm.exists_prime_dvd_sylow_normalizer_isNilpotent_and_not_isNilpotent_fin_three :
    (∃ p : ℕ, p.Prime ∧ p ∣ Nat.card (Equiv.Perm (Fin 3)) ∧
      ∀ P : Sylow p (Equiv.Perm (Fin 3)),
        Group.IsNilpotent
          ↥(Subgroup.normalizer
            ((P : Subgroup (Equiv.Perm (Fin 3))) : Set (Equiv.Perm (Fin 3))))) ∧
      ¬ Group.IsNilpotent (Equiv.Perm (Fin 3)) := by
  obtain ⟨hdvd, hP, hnnil⟩ := Equiv.Perm.two_dvd_and_sylow_two_normalizer_isNilpotent_fin_three
  exact ⟨⟨2, Nat.prime_two, hdvd, hP⟩, hnnil⟩

/-- Standard Lean axioms refutation witness: the non-abelian finite simple alternating group $A_5$
  does not
satisfy `Subgroup.HasStrictlySecondMaximalCoreIncrease`. -/
theorem alternatingGroup.not_hasStrictlySecondMaximalCoreIncrease_fin_five :
    ¬ Subgroup.HasStrictlySecondMaximalCoreIncrease (alternatingGroup (Fin 5)) := by
  intro h
  have hsimple : IsSimpleGroup (alternatingGroup (Fin 5)) :=
    alternatingGroup.isSimpleGroup (by simp)
  exact alternatingGroup.not_isSolvable_fin_five
    (IsSimpleGroup.isSolvable_of_hasStrictlySecondMaximalCoreIncrease h)

/-- Standard Lean axioms refutation witness: the non-abelian finite simple alternating group $A_5$
  does not
satisfy `Subgroup.HasSecondMaximalCoreIncrease`. -/
theorem alternatingGroup.not_hasSecondMaximalCoreIncrease_fin_five :
    ¬ Subgroup.HasSecondMaximalCoreIncrease (alternatingGroup (Fin 5)) :=
  fun h ↦ alternatingGroup.not_hasStrictlySecondMaximalCoreIncrease_fin_five
    h.hasStrictlySecondMaximalCoreIncrease

end SharpnessWitnesses

end PaperLib

end
