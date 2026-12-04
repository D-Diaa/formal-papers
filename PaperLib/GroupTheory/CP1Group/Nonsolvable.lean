module

public import PaperLib.GroupTheory.CP1Group.Basic
public import Mathlib.GroupTheory.SpecificGroups.Alternating

import PaperLib.GroupTheory.CP1Group.Frobenius
import PaperLib.GroupTheory.CP1Group.Solvable
import PaperLib.Meta.Megatheorem
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
import Mathlib.GroupTheory.Sylow

/-!
# Classification of Non-Solvable $\mathrm{CP}_1$-Groups

A finite group $G$ is a *$\mathrm{CP}_1$-group* (`Group.IsCP1 G`) if every non-trivial element of
$G$ has prime order. Combining the Suzuki–Feit–Thompson–Deaconescu classification of simple
non-solvable $\mathrm{CP}_1$-groups
(`Group.IsCP1.nonempty_mulEquiv_alternatingGroup_fin_five_of_isSimpleGroup`) with extension
reductions proved under standard Lean axioms, this module establishes the full classification of
non-solvable $\mathrm{CP}_1$-groups due to Deaconescu and Cheng–Deaconescu–Lang–Shi:

1. **Simple non-solvable pillar**: every simple non-solvable $\mathrm{CP}_1$-group is isomorphic to
   $A_5$ (`Group.IsCP1.nonempty_mulEquiv_alternatingGroup_fin_five_of_isSimpleGroup`).
2. **Solvable normal subgroup elimination**: under standard Lean axioms, if $G$ is a
   $\mathrm{CP}_1$-group and $N \trianglelefteq G$ is solvable with $G / N \cong A_5$, pulling back
   $A_4$ and $S_3$ subgroups through the Frobenius classification forces $N = \bot$
   (`Group.IsCP1.eq_bot_of_normal_isSolvable_quotient_alternatingGroup_fin_five`).
3. **Normal $A_5$ subgroup elimination**: under standard Lean axioms, if $G$ is a
   $\mathrm{CP}_1$-group with $N \trianglelefteq G$ and $N \cong A_5$, embedding
   $\mathrm{Aut}(A_5) \hookrightarrow \mathrm{Sym}(5)$ via commuting involutions forces $N = \top$
   (`Group.IsCP1.eq_top_of_normal_alternatingGroup_fin_five`).
4. **Full non-solvable classification**: a $\mathrm{CP}_1$-group $G$ is non-solvable if and only if
   $G \cong A_5$ (`Group.IsCP1.not_isSolvable_iff`, `@[megatheorem_corollary]`), paired with
   base-case and hypothesis-sharpness witnesses (under standard Lean axioms) on $A_5$,
   $\mathrm{Multiplicative}(\mathbb{Z}/2\mathbb{Z})$, and $A_6$.

## Main declarations

- `Group.IsCP1.nonempty_mulEquiv_alternatingGroup_fin_five_of_isSimpleGroup`
- `Group.not_isCP1_perm_fin_five`, `Group.not_isSolvable_alternatingGroup_fin_five`
- `Group.IsCP1.eq_bot_of_normal_isSolvable_quotient_alternatingGroup_fin_five`,
  `Group.IsCP1.eq_top_of_normal_alternatingGroup_fin_five`
- `Group.IsCP1.not_isSolvable_iff`
- `Group.isSimpleGroup_and_isCP1_and_not_isSolvable_alternatingGroup_fin_five`,
  `Group.isSimpleGroup_and_isCP1_and_not_mulEquiv_alternatingGroup_fin_five_zmod_two`,
  `Group.isSimpleGroup_and_not_isSolvable_and_not_mulEquiv_alternatingGroup_fin_five_alt_six`

## References

- M. Suzuki, *On a class of doubly transitive groups*, Ann. of Math. **75** (1962), 105–145.
- W. Feit and J. G. Thompson, *Solvability of groups of odd order*, Pacific J. Math. **13** (1963),
  775–1029.
- M. Deaconescu, *Classification of finite groups with all elements of prime order*, Proc. Amer.
  Math. Soc. **106** (1989), 625–629.
- K. N. Cheng, M. Deaconescu, M.-L. Lang, and W. J. Shi, *Corrigendum and addendum to
  "Classification of finite groups with all elements of prime order"*, Proc. Amer. Math. Soc.
  **117** (1993), 1205–1207.
-/

public section

namespace Group

universe u

section SimpleClassification

/-- **Suzuki–Feit–Thompson–Deaconescu Classification of Simple Non-Solvable
$\mathrm{CP}_1$-Groups** (M. Suzuki, *Ann. of Math.* **75** (1962), 105–145; W. Feit and
J. G. Thompson, *Pacific J. Math.* **13** (1963), 775–1029; M. Deaconescu, *Proc. Amer. Math.
Soc.* **106** (1989), 625–629; K. N. Cheng, M. Deaconescu, M.-L. Lang, and W. J. Shi, *Proc.
Amer. Math. Soc.* **117** (1993), 1205–1207): every non-solvable simple $\mathrm{CP}_1$-group is
isomorphic to the alternating group $A_5$. -/
megatheorem IsCP1.nonempty_mulEquiv_alternatingGroup_fin_five_of_isSimpleGroup
    {G : Type u} [Group G] [IsSimpleGroup G] (hG : IsCP1 G) (hns : ¬ IsSolvable G) :
    Nonempty (G ≃* alternatingGroup (Fin 5))

end SimpleClassification

section PermAndAlternatingPreliminaries

/-- The symmetric group $\mathrm{Sym}(5)$ is not a $\mathrm{CP}_1$-group (a $4$-cycle has composite
order $4$). -/
theorem not_isCP1_perm_fin_five : ¬ IsCP1 (Equiv.Perm (Fin 5)) := by
  intro h
  let c : Equiv.Perm (Fin 5) := Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 2 3
  have hc_ne : c ≠ 1 := by decide
  have hp : (orderOf c).Prime := h.prime_orderOf hc_ne
  have hc4 : c ^ 4 = 1 := by decide
  have hc2 : c ^ 2 ≠ 1 := by decide
  have hdvd : orderOf c ∣ 2 ^ 2 := orderOf_dvd_of_pow_eq_one hc4
  obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl
  · rw [hk] at hp; exact absurd hp (by decide)
  · rw [pow_one] at hk; rw [← hk, pow_orderOf_eq_one] at hc2; exact hc2 rfl
  · rw [hk] at hp; exact absurd hp (by decide)

private lemma not_isSolvable_alternatingGroup {α : Type*} [Fintype α] [DecidableEq α]
    (hα : 5 ≤ Nat.card α) : ¬ IsSolvable (alternatingGroup α) := by
  intro _
  have _ : IsSimpleGroup (alternatingGroup α) := alternatingGroup.isSimpleGroup hα
  have hlt : commutator (alternatingGroup α) < ⊤ :=
    IsSolvable.commutator_lt_top_of_nontrivial (alternatingGroup α)
  rcases Subgroup.Normal.eq_bot_or_eq_top (commutator (alternatingGroup α)) with hbot | htop
  · have hcomm : IsMulCommutative (alternatingGroup α) :=
      ⟨⟨fun a b ↦ commutatorElement_eq_one_iff_mul_comm.mp <|
        Subgroup.mem_bot.mp (hbot ▸ Subgroup.commutator_mem_commutator
          (Subgroup.mem_top a) (Subgroup.mem_top b))⟩⟩
    have hle3 : Nat.card α ≤ 3 := alternatingGroup.isMulCommutative_iff_card_le_three.mp hcomm
    omega
  · exact hlt.ne htop

/-- The alternating group $A_5$ is not solvable. -/
theorem not_isSolvable_alternatingGroup_fin_five : ¬ IsSolvable (alternatingGroup (Fin 5)) :=
  not_isSolvable_alternatingGroup (by simp)

private lemma natCard_alternatingGroup_fin_five : Nat.card (alternatingGroup (Fin 5)) = 60 := by
  rw [nat_card_alternatingGroup, Nat.card_fin]; decide

private lemma natCard_alternatingGroup_fin_six : Nat.card (alternatingGroup (Fin 6)) = 360 := by
  rw [nat_card_alternatingGroup, Nat.card_fin]; decide

private lemma natCard_perm_fin_five : Nat.card (Equiv.Perm (Fin 5)) = 120 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]; decide

private lemma prime_pow_mul_prime_eq_twelve_mul {p q a d : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) (heq : p ^ a * q = 12 * d) :
    p = 2 ∧ q = 3 ∧ 2 ≤ a ∧ d = 2 ^ (a - 2) := by
  have h4 : 4 ∣ p ^ a * q := ⟨3 * d, by linarith⟩
  have hq2 : q ≠ 2 := fun h2 ↦ by
    subst h2
    have h2p : 2 ∣ p := Nat.prime_two.dvd_of_dvd_pow (by omega : 2 ∣ p ^ a)
    exact hpq ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h2p).symm
  have h4pa : 4 ∣ p ^ a :=
    (((Nat.coprime_primes Nat.prime_two hq).mpr hq2.symm).pow_left 2).dvd_of_dvd_mul_right h4
  have hp2 : p = 2 := ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp
    (Nat.prime_two.dvd_of_dvd_pow (dvd_trans (by decide : 2 ∣ 4) h4pa))).symm
  subst hp2
  have h3q : 3 ∣ q :=
    ((by decide : Nat.Coprime 3 2).pow_right a).dvd_of_dvd_mul_left ⟨4 * d, by linarith⟩
  have hq3 : q = 3 := ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp h3q).symm
  subst hq3
  have h2a : 2 ^ a = 4 * d := by omega
  have ha2 : 2 ≤ a := by
    by_contra _; rcases (by omega : a = 0 ∨ a = 1) with rfl | rfl <;> omega
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ha2
  rw [pow_add] at h2a
  have hk : d = 2 ^ k := by omega
  exact ⟨rfl, rfl, ha2, by simpa using hk⟩

private theorem existsAltFourSubgroup :
    ∃ K : Subgroup (alternatingGroup (Fin 5)), Nonempty (K ≃* alternatingGroup (Fin 4)) := by
  let s₄ : Finset (Fin 5) := {0, 1, 2, 3}
  let f := alternatingGroup.ofSubtype s₄
  have hf_inj : Function.Injective f.rangeRestrict := fun x y hxy ↦
    alternatingGroup.ofSubtype_injective (congrArg Subtype.val hxy)
  let eRange : alternatingGroup ↥s₄ ≃* f.range :=
    MulEquiv.ofBijective f.rangeRestrict ⟨hf_inj, f.rangeRestrict_surjective⟩
  exact ⟨f.range, ⟨eRange.symm.trans (Equiv.altCongrHom (Fintype.equivFinOfCardEq (by decide)))⟩⟩

private theorem existsPermThreeSubgroup :
    ∃ S : Subgroup (alternatingGroup (Fin 5)), Nonempty (S ≃* Equiv.Perm (Fin 3)) := by
  let signPerm : ℤˣ →* Equiv.Perm (Fin 2) :=
    { toFun := fun u ↦ if u = 1 then 1 else Equiv.swap 0 1
      map_one' := rfl
      map_mul' := fun u v ↦ by
        rcases Int.units_eq_one_or u with rfl | rfl <;>
          rcases Int.units_eq_one_or v with rfl | rfl <;> decide }
  let eFin : Fin 3 ⊕ Fin 2 ≃ Fin 5 := finSumFinEquiv (m := 3) (n := 2)
  let rawHom : Equiv.Perm (Fin 3) →* Equiv.Perm (Fin 5) :=
    eFin.permCongrHom.toMonoidHom.comp ((Equiv.Perm.sumCongrHom (Fin 3) (Fin 2)).comp
      (MonoidHom.prod (MonoidHom.id _) (signPerm.comp Equiv.Perm.sign)))
  have hraw_inj : Function.Injective rawHom := fun σ τ h ↦ Equiv.ext fun k ↦ by
    simpa using Equiv.congr_fun (eFin.permCongrHom.injective h) (Sum.inl k)
  have hmem : ∀ σ : Equiv.Perm (Fin 3), rawHom σ ∈ alternatingGroup (Fin 5) := fun σ ↦ by
    rw [Equiv.Perm.mem_alternatingGroup]
    dsimp [rawHom]
    rw [Equiv.Perm.sign_permCongr, Equiv.Perm.sumCongrHom_apply, Equiv.Perm.sign_sumCongr]
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [signPerm, h]
  let emb : Equiv.Perm (Fin 3) →* alternatingGroup (Fin 5) :=
    ⟨⟨fun σ ↦ ⟨rawHom σ, hmem σ⟩, Subtype.ext (map_one rawHom)⟩,
      fun σ τ ↦ Subtype.ext (map_mul rawHom σ τ)⟩
  have hemb_inj : Function.Injective emb.rangeRestrict := fun _ _ h ↦
    hraw_inj (congrArg (Subtype.val ∘ Subtype.val) h)
  exact ⟨emb.range, ⟨(MulEquiv.ofBijective emb.rangeRestrict
    ⟨hemb_inj, emb.rangeRestrict_surjective⟩).symm⟩⟩

private lemma not_exists_normal_card_two_perm_fin_three :
    ¬ ∃ M : Subgroup (Equiv.Perm (Fin 3)), M.Normal ∧ Nat.card M = 2 := by
  rintro ⟨M, hM_norm, hcard⟩
  have hne_bot : M ≠ ⊥ := fun hbot ↦ by rw [hbot, Subgroup.card_bot] at hcard; omega
  have : Nontrivial M := M.bot_or_nontrivial.resolve_left hne_bot
  obtain ⟨τ₀, hτ₀⟩ := exists_ne (1 : M)
  have hτ_ne : (τ₀ : Equiv.Perm (Fin 3)) ≠ 1 := fun h1 ↦ hτ₀ (Subtype.ext h1)
  have hcent : ∀ g : Equiv.Perm (Fin 3), g * τ₀.1 * g⁻¹ = τ₀.1 := fun g ↦ by
    let u : M := ⟨g * τ₀.1 * g⁻¹, hM_norm.conj_mem τ₀.1 τ₀.2 g⟩
    have hu1 : u ≠ 1 := fun h1 ↦ hτ_ne (by
      have hv : g * τ₀.1 * g⁻¹ = 1 := congrArg Subtype.val h1
      calc τ₀.1 = g⁻¹ * (g * τ₀.1 * g⁻¹) * g := by group
        _ = 1 := by rw [hv]; group)
    by_contra huτ
    have hne_uτ : u ≠ τ₀ := fun h ↦ huτ (congrArg Subtype.val h)
    classical
    let s : Finset M := {1, τ₀, u}
    have hs3 : s.card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [hne_uτ.symm]
      · simp [hτ₀.symm, hu1.symm]
    have hs_le : s.card ≤ Fintype.card M := Finset.card_le_univ s
    rw [← Nat.card_eq_fintype_card, hcard] at hs_le; omega
  exact (by decide : ∀ τ : Equiv.Perm (Fin 3), τ ≠ 1 →
    ¬ (∀ g : Equiv.Perm (Fin 3), g * τ * g⁻¹ = τ)) τ₀.1 hτ_ne hcent

private lemma comap_surjective_to_model {G M L : Type*} [Group G] [Group M] [Group L]
    (hG : IsCP1 G) {N : Subgroup G} (hsolvN : IsSolvable N) {ψ : G →* M}
    (hψ_surj : Function.Surjective ψ) (hψ_ker : ψ.ker = N) (K : Subgroup M) (eK : K ≃* L)
    (hsolvL : IsSolvable L) (hnilL : ¬ IsNilpotent L) :
    let H := K.comap ψ
    ∃ ρ : H →* L,
      Function.Surjective ρ ∧
      Nat.card ρ.ker = Nat.card N ∧
      Nat.card H = Nat.card L * Nat.card N ∧
      IsSolvable H ∧
      ¬ IsNilpotent H := by
  have := hG.finite
  intro H
  let res : H →* K := ⟨⟨fun x ↦ ⟨ψ x.1, x.2⟩, Subtype.ext (map_one ψ)⟩,
    fun x y ↦ Subtype.ext (map_mul ψ x.1 y.1)⟩
  have hres_surj : Function.Surjective res := fun y ↦ by
    obtain ⟨g, hg⟩ := hψ_surj y.1
    exact ⟨⟨g, by change ψ g ∈ K; rw [hg]; exact y.2⟩, Subtype.ext hg⟩
  let ρ : H →* L := eK.toMonoidHom.comp res
  have hρ_surj : Function.Surjective ρ := eK.surjective.comp hres_surj
  have : Finite L := Finite.of_surjective ρ hρ_surj
  have hρ_ker : ρ.ker = N.subgroupOf H := by
    ext x; simp [ρ, res, MonoidHom.mem_ker, Subtype.ext_iff, ← hψ_ker, Subgroup.mem_subgroupOf]
  have hN_le : N ≤ H := fun n hn ↦ by
    change ψ n ∈ K
    rw [MonoidHom.mem_ker.mp (hψ_ker ▸ hn)]; exact K.one_mem
  let eKer : N.subgroupOf H ≃* N :=
    ⟨⟨fun x ↦ ⟨x.1.1, x.2⟩, fun n ↦ ⟨⟨n.1, hN_le n.2⟩, n.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩,
      fun _ _ ↦ rfl⟩
  have hcard_ker : Nat.card ρ.ker = Nat.card N := hρ_ker ▸ Nat.card_congr eKer.toEquiv
  let eQuot : H ⧸ ρ.ker ≃* L := QuotientGroup.quotientKerEquivOfSurjective ρ hρ_surj
  have hcardH : Nat.card H = Nat.card L * Nat.card N := by
    rw [Subgroup.card_eq_card_quotient_mul_card_subgroup ρ.ker,
      Nat.card_congr eQuot.toEquiv, hcard_ker]
  have hsolv_ker : IsSolvable ρ.ker :=
    hρ_ker ▸ isSolvable_of_isSolvable_injective (f := eKer.toMonoidHom) eKer.injective
  have hsolv_quot : IsSolvable (H ⧸ ρ.ker) :=
    isSolvable_of_isSolvable_injective (f := eQuot.toMonoidHom) eQuot.injective
  have hnilH : ¬ IsNilpotent H := fun hnil ↦ by
    obtain ⟨r, hr, _, hexpH⟩ := (hG.subgroup H).isNilpotent_iff.mp hnil
    have : Fact r.Prime := ⟨hr⟩
    have hL_p : IsPGroup r L := fun y ↦ by
      obtain ⟨x, rfl⟩ := hρ_surj y
      exact ⟨1, by rw [pow_one, ← map_pow, hexpH x, map_one]⟩
    exact hnilL hL_p.isNilpotent
  exact ⟨ρ, hρ_surj, hcard_ker, hcardH, isSolvable_of_subgroup_quotient ρ.ker, hnilH⟩

end PermAndAlternatingPreliminaries

section ExtensionReductions

/-- **Solvable normal subgroup elimination**: if $G$ is a $\mathrm{CP}_1$-group and
$N \trianglelefteq G$ is a solvable normal subgroup with $G / N \cong A_5$, then $N = \bot$. -/
theorem IsCP1.eq_bot_of_normal_isSolvable_quotient_alternatingGroup_fin_five
    {G : Type u} [Group G] (hG : IsCP1 G) (N : Subgroup G) [N.Normal]
    (hsolvN : IsSolvable N) (hq : Nonempty ((G ⧸ N) ≃* alternatingGroup (Fin 5))) :
    N = ⊥ := by
  have := hG.finite
  obtain ⟨eQ⟩ := hq
  let ψ : G →* alternatingGroup (Fin 5) := eQ.toMonoidHom.comp (QuotientGroup.mk' N)
  have hψ_surj : Function.Surjective ψ := eQ.surjective.comp (QuotientGroup.mk'_surjective N)
  have hψ_ker : ψ.ker = N := by ext x; simp [ψ]
  -- Step A: Pulling back `K₄ ≃* A₄` forces `Nat.card N = 2 ^ k`.
  obtain ⟨K₄, ⟨eK₄⟩⟩ := existsAltFourSubgroup
  obtain ⟨hsolvA4, hnilA4⟩ := isSolvable_and_not_isNilpotent_alternatingGroup_fin_four
  obtain ⟨_, _, _, hcardH₁, hsolvH₁, hnilH₁⟩ :=
    comap_surjective_to_model hG hsolvN hψ_surj hψ_ker K₄ eK₄ hsolvA4 hnilA4
  let H₁ := K₄.comap ψ
  obtain ⟨p₁, q₁, hp₁, hq₁, P₁, Q₁, hQ₁, hpq₁, hker₁, _, hcardQ₁⟩ :=
    (hG.subgroup H₁).isSolvable_and_not_isNilpotent_iff.mp ⟨hsolvH₁, hnilH₁⟩
  have hPQ₁ : (P₁ : Subgroup H₁).IsComplement' (Q₁ : Subgroup H₁) :=
    hker₁ ▸ TauCeti.frobeniusKernel_isComplement' hQ₁.isTISubgroup
  obtain ⟨a₁, ha₁⟩ := IsPGroup.iff_card.mp P₁.isPGroup
  have hcardA4 : Nat.card (alternatingGroup (Fin 4)) = 12 := by
    rw [nat_card_alternatingGroup, Nat.card_fin]; decide
  have hmul₁ : p₁ ^ a₁ * q₁ = 12 * Nat.card N := by
    have hprod : Nat.card P₁ * Nat.card Q₁ = Nat.card H₁ :=
      Nat.card_prod P₁ Q₁ ▸ Nat.card_congr (Equiv.ofBijective _ hPQ₁)
    rwa [ha₁, hcardQ₁, hcardH₁, hcardA4] at hprod
  obtain ⟨_, _, _, hcardN_pow⟩ :=
    prime_pow_mul_prime_eq_twelve_mul hp₁.out hq₁.out hpq₁ hmul₁
  set k := a₁ - 2
  by_cases hk0 : k = 0
  · rw [hk0, pow_zero] at hcardN_pow; exact Subgroup.card_eq_one.mp hcardN_pow
  -- Step B: If `k ≥ 1`, pulling back `S ≃* Perm (Fin 3)` yields a normal subgroup of size `2`
  -- in `Perm (Fin 3)`, contradiction.
  exfalso
  have hk1 : 1 ≤ k := by omega
  obtain ⟨S, ⟨eS⟩⟩ := existsPermThreeSubgroup
  obtain ⟨_, hsolvS3, hnilS3⟩ := isCP1_and_isSolvable_and_not_isNilpotent_perm_fin_three
  obtain ⟨ρ₂, hρ₂_surj, hcard_ker₂, hcardH₂, hsolvH₂, hnilH₂⟩ :=
    comap_surjective_to_model hG hsolvN hψ_surj hψ_ker S eS hsolvS3 hnilS3
  let H₂ := S.comap ψ
  obtain ⟨p₂, q₂, hp₂, hq₂, P₂, Q₂, hQ₂, hpq₂, hker₂, _, hcardQ₂⟩ :=
    (hG.subgroup H₂).isSolvable_and_not_isNilpotent_iff.mp ⟨hsolvH₂, hnilH₂⟩
  have hnormP₂ : (P₂ : Subgroup H₂).Normal :=
    hker₂ ▸ TauCeti.frobeniusKernelSubgroup_normal hQ₂.isTISubgroup
  have hPQ₂ : (P₂ : Subgroup H₂).IsComplement' (Q₂ : Subgroup H₂) :=
    hker₂ ▸ TauCeti.frobeniusKernel_isComplement' hQ₂.isTISubgroup
  obtain ⟨a₂, ha₂⟩ := IsPGroup.iff_card.mp P₂.isPGroup
  have hcardS3 : Nat.card (Equiv.Perm (Fin 3)) = 6 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]; decide
  have hk_split : 6 * 2 ^ k = 12 * 2 ^ (k - 1) := by
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hk1
    rw [hm, Nat.add_sub_cancel_left, pow_add]; ring
  have hmul₂ : p₂ ^ a₂ * q₂ = 12 * 2 ^ (k - 1) := by
    have hprod : Nat.card P₂ * Nat.card Q₂ = Nat.card H₂ :=
      Nat.card_prod P₂ Q₂ ▸ Nat.card_congr (Equiv.ofBijective _ hPQ₂)
    rwa [ha₂, hcardQ₂, hcardH₂, hcardS3, hcardN_pow, hk_split] at hprod
  obtain ⟨rfl, rfl, ha₂2, hpow_eq⟩ :=
    prime_pow_mul_prime_eq_twelve_mul hp₂.out hq₂.out hpq₂ hmul₂
  have hcardP₂ : Nat.card P₂ = 2 ^ (k + 1) := by
    rw [ha₂]
    obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le ha₂2
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hk1
    rw [hm, Nat.add_sub_cancel_left, Nat.add_sub_cancel_left] at hpow_eq
    rw [hm, pow_add, ← hpow_eq]; ring
  have hcard_quotP₂ : Nat.card (H₂ ⧸ (P₂ : Subgroup H₂)) = 3 := by
    have hqP : Nat.card H₂ = Nat.card (H₂ ⧸ (P₂ : Subgroup H₂)) * Nat.card P₂ :=
      Subgroup.card_eq_card_quotient_mul_card_subgroup (P₂ : Subgroup H₂)
    rw [hcardH₂, hcardS3, hcardN_pow, hcardP₂, show 6 * 2 ^ k = 3 * 2 ^ (k + 1) by ring] at hqP
    exact Nat.eq_of_mul_eq_mul_right (by positivity : 0 < 2 ^ (k + 1)) hqP.symm
  have hker_le_P₂ : ρ₂.ker ≤ (P₂ : Subgroup H₂) := fun x hx ↦ by
    have hx_ord : orderOf x ∣ 2 ^ k := by
      change orderOf ((⟨x, hx⟩ : ρ₂.ker) : H₂) ∣ 2 ^ k
      rw [Subgroup.orderOf_coe, ← hcardN_pow, ← hcard_ker₂]
      exact orderOf_dvd_natCard (⟨x, hx⟩ : ρ₂.ker)
    let u : H₂ ⧸ (P₂ : Subgroup H₂) := QuotientGroup.mk' (P₂ : Subgroup H₂) x
    have hu1 : orderOf u ∣ 1 :=
      ((by decide : Nat.Coprime 3 2).pow_right k).gcd_eq_one ▸
        Nat.dvd_gcd (hcard_quotP₂ ▸ orderOf_dvd_natCard u) ((orderOf_map_dvd _ x).trans hx_ord)
    exact (QuotientGroup.eq_one_iff x).mp (orderOf_eq_one_iff.mp (Nat.dvd_one.mp hu1))
  let M₃ : Subgroup (Equiv.Perm (Fin 3)) := (P₂ : Subgroup H₂).map ρ₂
  have hM₃_norm : M₃.Normal := ⟨fun y hy s ↦ by
    obtain ⟨x, hxP, rfl⟩ := hy; obtain ⟨g, rfl⟩ := hρ₂_surj s
    exact ⟨g * x * g⁻¹, hnormP₂.conj_mem x hxP g, by simp⟩⟩
  let φP : P₂ →* M₃ := ⟨⟨fun x ↦ ⟨ρ₂ x.1, x.1, x.2, rfl⟩, Subtype.ext (map_one ρ₂)⟩,
    fun x y ↦ Subtype.ext (map_mul ρ₂ x.1 y.1)⟩
  have hφP_surj : Function.Surjective φP := fun ⟨_, x, hxP, rfl⟩ ↦ ⟨⟨x, hxP⟩, rfl⟩
  let eKerP : φP.ker ≃* ρ₂.ker :=
    ⟨⟨fun x ↦ ⟨x.1.1, MonoidHom.mem_ker.mpr (congrArg Subtype.val x.2)⟩,
      fun z ↦ ⟨⟨z.1, hker_le_P₂ z.2⟩, MonoidHom.mem_ker.mpr (Subtype.ext z.2)⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
  have hcardM₃ : Nat.card M₃ = 2 := by
    have hqM : Nat.card P₂ = Nat.card (P₂ ⧸ φP.ker) * Nat.card φP.ker :=
      Subgroup.card_eq_card_quotient_mul_card_subgroup φP.ker
    rw [hcardP₂, Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective φP hφP_surj).toEquiv,
      Nat.card_congr eKerP.toEquiv, hcard_ker₂, hcardN_pow] at hqM
    have h2 : 2 * 2 ^ k = Nat.card M₃ * 2 ^ k := by
      calc 2 * 2 ^ k = 2 ^ (k + 1) := by ring
        _ = Nat.card M₃ * 2 ^ k := hqM
    exact Nat.eq_of_mul_eq_mul_right (by positivity : 0 < 2 ^ k) h2.symm
  exact not_exists_normal_card_two_perm_fin_three ⟨M₃, hM₃_norm, hcardM₃⟩

private def baseKleinPerm : Fin 3 → Equiv.Perm (Fin 5)
  | 0 => Equiv.swap 0 1 * Equiv.swap 2 3
  | 1 => Equiv.swap 0 2 * Equiv.swap 1 3
  | 2 => Equiv.swap 0 3 * Equiv.swap 1 2

private lemma kleinianPerm_mem_alt (p : Fin 5 × Fin 3) :
    Equiv.swap p.1 4 * baseKleinPerm p.2 * Equiv.swap p.1 4 ∈ alternatingGroup (Fin 5) := by
  rw [Equiv.Perm.mem_alternatingGroup]; revert p; decide

private def kleinInv (p : Fin 5 × Fin 3) : alternatingGroup (Fin 5) :=
  ⟨Equiv.swap p.1 4 * baseKleinPerm p.2 * Equiv.swap p.1 4, kleinianPerm_mem_alt p⟩

private def fixedFinFive (g : Equiv.Perm (Fin 5)) : Fin 5 :=
  if g 0 = 0 then 0 else if g 1 = 1 then 1 else if g 2 = 2 then 2 else if g 3 = 3 then 3 else 4

private lemma altFive_involution_eq_kleinInv (x : alternatingGroup (Fin 5)) (hx1 : x ≠ 1)
    (hx2 : x ^ 2 = 1) :
    x = kleinInv (fixedFinFive x.1, 0) ∨ x = kleinInv (fixedFinFive x.1, 1) ∨
      x = kleinInv (fixedFinFive x.1, 2) := by
  revert x hx1 hx2; decide

private lemma altFive_involution_exists_kleinInv {x : alternatingGroup (Fin 5)} (hx1 : x ≠ 1)
    (hx2 : x ^ 2 = 1) : ∃ r : Fin 3, x = kleinInv (fixedFinFive x.1, r) := by
  rcases altFive_involution_eq_kleinInv x hx1 hx2 with h | h | h
  · exact ⟨0, h⟩
  · exact ⟨1, h⟩
  · exact ⟨2, h⟩

private lemma kleinInv_ne_one_and_sq (p : Fin 5 × Fin 3) :
    kleinInv p ≠ 1 ∧ kleinInv p ^ 2 = 1 := by revert p; decide

private lemma kleinInv_fixedFinFive (p : Fin 5 × Fin 3) :
    fixedFinFive (kleinInv p).1 = p.1 := by revert p; decide

private lemma kleinInv_fix_iff (p : Fin 5 × Fin 3) (k : Fin 5) :
    (kleinInv p).1 k = k ↔ k = p.1 := by revert p k; decide

private lemma altFive_involution_fix_iff {x : alternatingGroup (Fin 5)} (hx1 : x ≠ 1)
    (hx2 : x ^ 2 = 1) (k : Fin 5) :
    x.1 k = k ↔ k = fixedFinFive x.1 := by
  obtain ⟨r, hr⟩ := altFive_involution_exists_kleinInv hx1 hx2
  conv_lhs => rw [hr]
  exact kleinInv_fix_iff (fixedFinFive x.1, r) k

private lemma kleinInv_conj_swap_self (j : Fin 5) (r : Fin 3) :
    MulAut.conj (Equiv.swap j 4) (kleinInv (j, r)).1 = (kleinInv (4, r)).1 := by
  revert j r; decide

private lemma kleinInv_conj_swap_mem (j : Fin 5) (q : Fin 5 × Fin 3) :
    let k := Equiv.swap j 4 q.1
    MulAut.conj (Equiv.swap j 4) (kleinInv q).1 = (kleinInv (k, 0)).1 ∨
      MulAut.conj (Equiv.swap j 4) (kleinInv q).1 = (kleinInv (k, 1)).1 ∨
      MulAut.conj (Equiv.swap j 4) (kleinInv q).1 = (kleinInv (k, 2)).1 := by
  revert j q; decide

private lemma kleinInv_four_comm_iff (r : Fin 3) (q : Fin 5 × Fin 3) :
    kleinInv (4, r) * kleinInv q = kleinInv q * kleinInv (4, r) ↔ q.1 = 4 := by
  revert r q; decide

private lemma kleinInv_comm_iff (p q : Fin 5 × Fin 3) :
    kleinInv p * kleinInv q = kleinInv q * kleinInv p ↔ p.1 = q.1 := by
  let φ : MulAut (Equiv.Perm (Fin 5)) := MulAut.conj (Equiv.swap p.1 4)
  have hφp : φ (kleinInv p).1 = (kleinInv (4, p.2)).1 := kleinInv_conj_swap_self p.1 p.2
  obtain ⟨s, hφq⟩ : ∃ s : Fin 3, φ (kleinInv q).1 = (kleinInv (Equiv.swap p.1 4 q.1, s)).1 := by
    rcases kleinInv_conj_swap_mem p.1 q with h | h | h
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
    · exact ⟨2, h⟩
  have hcomm : (kleinInv p * kleinInv q = kleinInv q * kleinInv p) ↔
      (kleinInv (4, p.2) * kleinInv (Equiv.swap p.1 4 q.1, s) =
        kleinInv (Equiv.swap p.1 4 q.1, s) * kleinInv (4, p.2)) := by
    simp only [Subtype.ext_iff, Subgroup.coe_mul]
    rw [← φ.injective.eq_iff, map_mul, map_mul, hφp, hφq]
  rw [hcomm, kleinInv_four_comm_iff]
  refine ⟨fun h ↦ by simpa using (congrArg (Equiv.swap p.1 4) h).symm, fun h ↦ ?_⟩
  dsimp; rw [← h]; exact Equiv.swap_apply_left p.1 4

private lemma altFive_involution_comm_iff {x y : alternatingGroup (Fin 5)}
    (hx1 : x ≠ 1) (hx2 : x ^ 2 = 1) (hy1 : y ≠ 1) (hy2 : y ^ 2 = 1) :
    x * y = y * x ↔ fixedFinFive x.1 = fixedFinFive y.1 := by
  obtain ⟨rx, hrx⟩ := altFive_involution_exists_kleinInv hx1 hx2
  obtain ⟨ry, hry⟩ := altFive_involution_exists_kleinInv hy1 hy2
  conv_lhs => rw [hrx, hry]
  exact kleinInv_comm_iff (fixedFinFive x.1, rx) (fixedFinFive y.1, ry)

private def autAltFiveFun (α : MulAut (alternatingGroup (Fin 5))) (i : Fin 5) : Fin 5 :=
  fixedFinFive (α (kleinInv (i, 0))).1

private lemma fixedFinFive_aut_apply (α : MulAut (alternatingGroup (Fin 5)))
    {x : alternatingGroup (Fin 5)} (hx1 : x ≠ 1) (hx2 : x ^ 2 = 1) :
    fixedFinFive (α x).1 = autAltFiveFun α (fixedFinFive x.1) := by
  let i := fixedFinFive x.1
  obtain ⟨hu1, hu2⟩ := kleinInv_ne_one_and_sq (i, 0)
  have hcomm : x * kleinInv (i, 0) = kleinInv (i, 0) * x :=
    (altFive_involution_comm_iff hx1 hx2 hu1 hu2).mpr (kleinInv_fixedFinFive (i, 0)).symm
  have hαx1 : α x ≠ 1 := fun h1 ↦ hx1 (α.injective (h1.trans (map_one α).symm))
  have hαx2 : α x ^ 2 = 1 := by rw [← map_pow, hx2, map_one]
  have hαu1 : α (kleinInv (i, 0)) ≠ 1 := fun h1 ↦ hu1 (α.injective (h1.trans (map_one α).symm))
  have hαu2 : α (kleinInv (i, 0)) ^ 2 = 1 := by rw [← map_pow, hu2, map_one]
  have hα_comm : α x * α (kleinInv (i, 0)) = α (kleinInv (i, 0)) * α x := by
    rw [← map_mul, hcomm, map_mul]
  exact (altFive_involution_comm_iff hαx1 hαx2 hαu1 hαu2).mp hα_comm

private lemma autAltFiveFun_one (i : Fin 5) : autAltFiveFun 1 i = i :=
  kleinInv_fixedFinFive (i, 0)

private lemma autAltFiveFun_mul (α β : MulAut (alternatingGroup (Fin 5))) (i : Fin 5) :
    autAltFiveFun (α * β) i = autAltFiveFun α (autAltFiveFun β i) := by
  obtain ⟨hu1, hu2⟩ := kleinInv_ne_one_and_sq (i, 0)
  have hβ1 : β (kleinInv (i, 0)) ≠ 1 := fun h1 ↦ hu1 (β.injective (h1.trans (map_one β).symm))
  have hβ2 : β (kleinInv (i, 0)) ^ 2 = 1 := by rw [← map_pow, hu2, map_one]
  exact fixedFinFive_aut_apply α hβ1 hβ2

private def autToPermFive : MulAut (alternatingGroup (Fin 5)) →* Equiv.Perm (Fin 5) where
  toFun α :=
    { toFun := autAltFiveFun α
      invFun := autAltFiveFun α⁻¹
      left_inv := fun i ↦ by rw [← autAltFiveFun_mul, inv_mul_cancel, autAltFiveFun_one]
      right_inv := fun i ↦ by rw [← autAltFiveFun_mul, mul_inv_cancel, autAltFiveFun_one] }
  map_one' := Equiv.ext autAltFiveFun_one
  map_mul' α β := Equiv.ext (autAltFiveFun_mul α β)

private lemma autToPermFive_conj (g : alternatingGroup (Fin 5)) :
    autToPermFive (MulAut.conj g) = g.1 := by
  refine Equiv.ext fun i ↦ ?_
  obtain ⟨hu1, hu2⟩ := kleinInv_ne_one_and_sq (i, 0)
  have hc1 : MulAut.conj g (kleinInv (i, 0)) ≠ 1 :=
    fun h1 ↦ hu1 ((MulAut.conj g).injective (h1.trans (map_one (MulAut.conj g)).symm))
  have hc2 : (MulAut.conj g (kleinInv (i, 0))) ^ 2 = 1 := by
    rw [← map_pow (MulAut.conj g), hu2, map_one]
  have hfix : (MulAut.conj g (kleinInv (i, 0))).1 (g.1 i) = g.1 i := by
    have hui : (kleinInv (i, 0)).1 i = i := (kleinInv_fix_iff (i, 0) i).mpr rfl
    change (g.1 * (kleinInv (i, 0)).1 * g.1⁻¹) (g.1 i) = g.1 i
    simp [Equiv.Perm.mul_apply, hui]
  exact ((altFive_involution_fix_iff hc1 hc2 (g.1 i)).mp hfix).symm

private lemma autToPermFive_injective : Function.Injective autToPermFive := by
  rw [injective_iff_map_eq_one]
  intro α hα
  refine MulEquiv.ext fun g ↦ Subtype.ext ?_
  have hconj_eq : MulAut.conj (α g) = α * MulAut.conj g * α⁻¹ := by
    ext y; simp [MulAut.mul_apply, MulAut.conj_apply]
  have hperm := congrArg autToPermFive hconj_eq
  rwa [autToPermFive_conj, map_mul, map_mul, map_inv, autToPermFive_conj, hα, one_mul, inv_one,
    mul_one] at hperm

/-- **Normal $A_5$ subgroup elimination**: if $G$ is a $\mathrm{CP}_1$-group and
$N \trianglelefteq G$ is a normal subgroup isomorphic to $A_5$, then $N = \top$. -/
theorem IsCP1.eq_top_of_normal_alternatingGroup_fin_five
    {G : Type u} [Group G] (hG : IsCP1 G) (N : Subgroup G) [hN : N.Normal]
    (he : Nonempty (N ≃* alternatingGroup (Fin 5))) :
    N = ⊤ := by
  have := hG.finite
  obtain ⟨eN⟩ := he
  let trAut : MulAut N →* MulAut (alternatingGroup (Fin 5)) :=
    ⟨⟨fun f ↦ eN.symm.trans (f.trans eN), by ext y; simp⟩,
      fun f₁ f₂ ↦ by ext y; simp [MulAut.mul_apply]⟩
  have htr_inj : Function.Injective trAut := fun _ _ h ↦ by
    ext n; simpa using eN.injective (MulEquiv.congr_fun h (eN n))
  let Φ : G →* Equiv.Perm (Fin 5) := autToPermFive.comp (trAut.comp MulAut.conjNormal)
  have hΦ_inj : Function.Injective Φ := by
    rw [injective_iff_map_eq_one]; intro g hg
    have hconj1 : (MulAut.conjNormal g : MulAut N) = 1 :=
      htr_inj (autToPermFive_injective (by simpa [Φ] using hg))
    have hcommN : ∀ n : N, Commute g (n : G) := fun n ↦ by
      have hn : MulAut.conjNormal g n = (1 : MulAut N) n :=
        congrArg (fun f : MulAut N ↦ f n) hconj1
      have hval : g * (n : G) * g⁻¹ = (n : G) := by
        simpa [MulAut.conjNormal_apply] using congrArg Subtype.val hn
      exact mul_inv_eq_iff_eq_mul.mp hval
    by_contra hg1
    have hp_g : (orderOf g).Prime := hG.prime_orderOf hg1
    let a₂ : alternatingGroup (Fin 5) := kleinInv (4, 0)
    let a₃ : alternatingGroup (Fin 5) :=
      ⟨Equiv.swap 0 1 * Equiv.swap 1 2, by rw [Equiv.Perm.mem_alternatingGroup]; decide⟩
    have ha₂_ord : orderOf a₂ = 2 :=
      orderOf_eq_prime (kleinInv_ne_one_and_sq (4, 0)).2 (kleinInv_ne_one_and_sq (4, 0)).1
    have ha₃_ord : orderOf a₃ = 3 := orderOf_eq_prime (by decide) (by decide)
    have hn₂_ord : orderOf ((eN.symm a₂ : N) : G) = 2 := (Subgroup.orderOf_coe _).trans
      ((orderOf_injective eN.symm.toMonoidHom eN.symm.injective a₂).trans ha₂_ord)
    have hn₃_ord : orderOf ((eN.symm a₃ : N) : G) = 3 := (Subgroup.orderOf_coe _).trans
      ((orderOf_injective eN.symm.toMonoidHom eN.symm.injective a₃).trans ha₃_ord)
    by_cases hr2 : orderOf g = 2
    · exact hG.not_commute_of_prime_orderOf_ne hp_g Nat.prime_three (by omega) rfl hn₃_ord
        (hcommN (eN.symm a₃))
    · exact hG.not_commute_of_prime_orderOf_ne hp_g Nat.prime_two hr2 rfl hn₂_ord
        (hcommN (eN.symm a₂))
  let eG_range : G ≃* Φ.range := MulEquiv.ofBijective Φ.rangeRestrict
    ⟨fun _ _ h ↦ hΦ_inj (congrArg Subtype.val h), Φ.rangeRestrict_surjective⟩
  have hcardG_eq : Nat.card G = Nat.card Φ.range := Nat.card_congr eG_range.toEquiv
  have hdvd120 : Nat.card G ∣ 120 :=
    hcardG_eq.symm ▸ natCard_perm_fin_five ▸ Subgroup.card_subgroup_dvd_card Φ.range
  have hcardN : Nat.card N = 60 :=
    (Nat.card_congr eN.toEquiv).trans natCard_alternatingGroup_fin_five
  obtain ⟨c, hc⟩ := hcardN ▸ Subgroup.card_subgroup_dvd_card N
  have hc_pos : 0 < c := by have := Nat.card_pos (α := G); omega
  have hc_le : 60 * c ≤ 120 := Nat.le_of_dvd (by decide) (hc ▸ hdvd120)
  rcases (by omega : c = 1 ∨ c = 2) with rfl | rfl
  · exact N.eq_top_of_card_eq (hcardN.trans hc.symm)
  · exfalso
    have htop : Φ.range = ⊤ :=
      Φ.range.eq_top_of_card_eq (hcardG_eq.symm.trans (hc.trans natCard_perm_fin_five.symm))
    exact not_isCP1_perm_fin_five
      (hG.of_mulEquiv (MulEquiv.ofBijective Φ ⟨hΦ_inj, MonoidHom.range_eq_top.mp htop⟩))

end ExtensionReductions

section NonsolvableClassification

/-- **Classification of Non-Solvable $\mathrm{CP}_1$-Groups** (Deaconescu;
Cheng–Deaconescu–Lang–Shi): a $\mathrm{CP}_1$-group $G$ is non-solvable if and only if $G$ is
isomorphic to the alternating group $A_5$. -/
@[megatheorem_corollary]
theorem IsCP1.not_isSolvable_iff {G : Type u} [Group G] (hG : IsCP1 G) :
    ¬ IsSolvable G ↔ Nonempty (G ≃* alternatingGroup (Fin 5)) := by
  refine ⟨?_, fun ⟨e⟩ _ ↦ not_isSolvable_alternatingGroup_fin_five
    (isSolvable_of_surjective (f := e.toMonoidHom) e.surjective)⟩
  suffices ∀ (n : ℕ) (H : Type u) [Group H],
      IsCP1 H → Nat.card H = n → ¬ IsSolvable H → Nonempty (H ≃* alternatingGroup (Fin 5)) from
    this (Nat.card G) G hG rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro H _ hH hcard hns
    have := hH.finite
    have hnt : Nontrivial H := by
      by_contra hnot; rw [not_nontrivial_iff_subsingleton] at hnot; exact hns inferInstance
    by_cases hsimp : IsSimpleGroup H
    · exact hH.nonempty_mulEquiv_alternatingGroup_fin_five_of_isSimpleGroup hns
    · rw [isSimpleGroup_iff] at hsimp
      push Not at hsimp
      obtain ⟨N, hN_norm, hN_bot, hN_top⟩ := hsimp hnt
      by_cases hsolvN : IsSolvable N
      · have hnsQ : ¬ IsSolvable (H ⧸ N) := fun _ ↦ hns (isSolvable_of_subgroup_quotient N)
        have hntN : Nontrivial N := N.bot_or_nontrivial.resolve_left hN_bot
        have hltQ : Nat.card (H ⧸ N) < n := by
          rw [← hcard, Subgroup.card_eq_card_quotient_mul_card_subgroup N]
          exact lt_mul_of_one_lt_right Nat.card_pos Finite.one_lt_card
        exact absurd (hH.eq_bot_of_normal_isSolvable_quotient_alternatingGroup_fin_five N hsolvN
          (ih (Nat.card (H ⧸ N)) hltQ (H ⧸ N) (hH.quotient N) rfl hnsQ)) hN_bot
      · have hne_card : Nat.card N ≠ Nat.card H := fun heq ↦ hN_top (N.eq_top_of_card_eq heq)
        have hle_card : Nat.card N ≤ Nat.card H :=
          Nat.le_of_dvd Nat.card_pos (Subgroup.card_subgroup_dvd_card N)
        exact absurd (hH.eq_top_of_normal_alternatingGroup_fin_five N
          (ih (Nat.card N) (by omega) N (hH.subgroup N) rfl hsolvN)) hN_top

/-- Base-case witness under standard Lean axioms: the alternating group $A_5$ is a simple,
non-solvable $\mathrm{CP}_1$-group. -/
theorem isSimpleGroup_and_isCP1_and_not_isSolvable_alternatingGroup_fin_five :
    IsSimpleGroup (alternatingGroup (Fin 5)) ∧
      IsCP1 (alternatingGroup (Fin 5)) ∧
      ¬ IsSolvable (alternatingGroup (Fin 5)) :=
  ⟨alternatingGroup.isSimpleGroup (by simp),
    isCP1_alternatingGroup_fin_five,
    not_isSolvable_alternatingGroup_fin_five⟩

/-- Hypothesis-sharpness counterexample under standard Lean axioms (dropping `¬ IsSolvable G`):
$\mathrm{Multiplicative}(\mathbb{Z}/2\mathbb{Z})$ is a simple $\mathrm{CP}_1$-group that is not
isomorphic to $A_5$. -/
theorem isSimpleGroup_and_isCP1_and_not_mulEquiv_alternatingGroup_fin_five_zmod_two :
    IsSimpleGroup (Multiplicative (ZMod 2)) ∧
      IsCP1 (Multiplicative (ZMod 2)) ∧
      IsEmpty (Multiplicative (ZMod 2) ≃* alternatingGroup (Fin 5)) := by
  have hcard2 : Nat.card (Multiplicative (ZMod 2)) = 2 :=
    (Nat.card_congr Multiplicative.toAdd).trans (Nat.card_zmod 2)
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hP2 : IsPGroup 2 (Multiplicative (ZMod 2)) := IsPGroup.of_card (n := 1) (by simp)
  refine ⟨hP2.isSimpleGroup_iff_card_eq.mpr hcard2,
    isCP1_of_isPGroup_pow_eq_one Nat.prime_two (by decide), ⟨fun e ↦ ?_⟩⟩
  have heq := Nat.card_congr e.toEquiv
  rw [hcard2, natCard_alternatingGroup_fin_five] at heq; omega

/-- Hypothesis-sharpness counterexample under standard Lean axioms (dropping `IsCP1 G`):
the alternating group $A_6$ is a simple non-solvable group that is not isomorphic to $A_5$. -/
theorem isSimpleGroup_and_not_isSolvable_and_not_mulEquiv_alternatingGroup_fin_five_alt_six :
    IsSimpleGroup (alternatingGroup (Fin 6)) ∧
      ¬ IsSolvable (alternatingGroup (Fin 6)) ∧
      IsEmpty (alternatingGroup (Fin 6) ≃* alternatingGroup (Fin 5)) := by
  refine ⟨alternatingGroup.isSimpleGroup (by simp),
    not_isSolvable_alternatingGroup (by simp), ⟨fun e ↦ ?_⟩⟩
  have heq := Nat.card_congr e.toEquiv
  rw [natCard_alternatingGroup_fin_six, natCard_alternatingGroup_fin_five] at heq; omega

end NonsolvableClassification

end Group
