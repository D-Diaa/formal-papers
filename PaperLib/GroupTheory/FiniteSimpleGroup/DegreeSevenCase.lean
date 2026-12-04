module

public import PaperLib.GroupTheory.FiniteSimpleGroup.AffineEight
public import PaperLib.GroupTheory.FiniteSimpleGroup.DegreeSixSub

import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
import Mathlib.GroupTheory.Sylow
import TauCeti.GroupTheory.Perm.Jordan

/-!
# Degree-7 Case of the Liebeck–Praeger–Saxl Alternating Factorization Theorem

Provides reusable small-degree alternating helpers and proves the `n = 7` case of
`Equiv.Perm.lps_alternating_factorization`.

## Main declarations

- `Equiv.Perm.isPretransitive_of_isCycle_support_card_eq`: a subgroup containing a full-length
  cycle is transitive.
- `Equiv.Perm.alternatingGroup_le_of_fifteen_dvd_card_five`: any subgroup of `S_5` of order
  divisible by `15` contains `A_5`.
- `Equiv.Perm.deg_six_five_dvd_dichotomy`: any subgroup of `S_6` not containing `A_6` with order
  divisible by `5` either fixes a point or is transitive with `|M ⊓ A_6| = 60` and `|M| ∣ 120`.
- `Equiv.Perm.hasHomogeneousSubfactorPair_of_orbit_restrict_ge_right`: builds a homogeneous
  subfactor pair from a `K`-invariant subset `Δ` with `A_Δ ≤ K|_Δ`.
- `Equiv.Perm.lps_alternating_deg_seven`: every factorization `G = H K` with `A_7 ≤ G ≤ S_7`,
  neither factor containing `A_7`, and `H` solvable satisfies `HasHomogeneousSubfactorPair 7 H K`.
-/

@[expose] public section

namespace Equiv.Perm

section DegreeSeven

private def permCongrMulEquiv {α β : Type*} (e : α ≃ β) : Perm α ≃* Perm β where
  toEquiv := Equiv.permCongr e
  map_mul' σ τ := Equiv.permCongr_mul e σ τ

/-- If a subgroup `H ≤ Perm α` contains a single cycle whose support has size `Fintype.card α`,
then `H` is transitive on `α`. -/
theorem isPretransitive_of_isCycle_support_card_eq {α : Type*} [Fintype α] [DecidableEq α]
    {H : Subgroup (Perm α)} {σ : Perm α} (hσH : σ ∈ H) (hσcyc : σ.IsCycle)
    (hsupp : σ.support.card = Fintype.card α) :
    MulAction.IsPretransitive H α := by
  have huniv : σ.support = Finset.univ := Finset.eq_univ_of_card σ.support hsupp
  constructor
  intro x y
  have hx : σ x ≠ x := Perm.mem_support.mp (huniv ▸ Finset.mem_univ x)
  have hy : σ y ≠ y := Perm.mem_support.mp (huniv ▸ Finset.mem_univ y)
  obtain ⟨k, hk⟩ := hσcyc.sameCycle hx hy
  exact ⟨⟨σ, hσH⟩ ^ k, hk⟩

/-- On a 5-element set `α`, any subgroup `M ≤ Perm α` with `5 ∣ |M|` and `3 ∣ |M|` contains
`alternatingGroup α`. -/
theorem alternatingGroup_le_of_fifteen_dvd_card_five {α : Type*} [Fintype α] [DecidableEq α]
    (hcard : Fintype.card α = 5) {M : Subgroup (Perm α)}
    (h5 : 5 ∣ Nat.card M) (h3 : 3 ∣ Nat.card M) :
    alternatingGroup α ≤ M := by
  classical
  let e : α ≃ Fin 5 := Fintype.equivFinOfCardEq hcard
  let φ : Perm α ≃* Perm (Fin 5) := permCongrMulEquiv e
  let M' : Subgroup (Perm (Fin 5)) := M.map φ.toMonoidHom
  have hM'_card : Nat.card M' = Nat.card M := by
    let eqv : M ≃ M' := Equiv.ofBijective
      (fun g ↦ ⟨φ g.1, ⟨g.1, g.2, rfl⟩⟩)
      ⟨fun a b h ↦ Subtype.ext (φ.injective (congrArg Subtype.val h)),
       fun ⟨y, x, hx, hxy⟩ ↦ ⟨⟨x, hx⟩, Subtype.ext hxy⟩⟩
    exact (Nat.card_congr eqv).symm
  have h5' : 5 ∣ Nat.card M' := hM'_card ▸ h5
  have h3' : 3 ∣ Nat.card M' := hM'_card ▸ h3
  let MA' : Subgroup (Perm (Fin 5)) := M' ⊓ alternatingGroup (Fin 5)
  have h15_MA' : 15 ∣ Nat.card MA' := by
    have h5A : 5 ∣ Nat.card MA' := by
      rcases card_inf_alternating_eq_or_two_mul M' with ⟨_, h⟩ | ⟨_, h⟩
      · exact h ▸ h5'
      · exact (Nat.Coprime.dvd_of_dvd_mul_left (by decide : Nat.Coprime 5 2) (h ▸ h5'))
    have h3A : 3 ∣ Nat.card MA' := by
      rcases card_inf_alternating_eq_or_two_mul M' with ⟨_, h⟩ | ⟨_, h⟩
      · exact h ▸ h3'
      · exact (Nat.Coprime.dvd_of_dvd_mul_left (by decide : Nat.Coprime 3 2) (h ▸ h3'))
    exact (show Nat.Coprime 5 3 by decide).mul_dvd_of_dvd_of_dvd h5A h3A
  let N : Subgroup (alternatingGroup (Fin 5)) := MA'.subgroupOf (alternatingGroup (Fin 5))
  have hN_card : Nat.card N = Nat.card MA' :=
    Nat.card_congr (Subgroup.subgroupOfEquivOfLe inf_le_right).toEquiv
  have hA5_card : Nat.card (alternatingGroup (Fin 5)) = 60 := by
    rw [card_alternatingGroup_fin (by decide)]; decide
  have hidx_le4 : N.index ≤ 4 := by
    have hmul := Subgroup.card_mul_index N
    rw [hA5_card, hN_card] at hmul
    obtain ⟨c, hc⟩ := h15_MA'
    have hpos : 0 < Nat.card MA' := Nat.card_pos
    have hcpos : 1 ≤ c := by omega
    rw [hc] at hmul
    nlinarith
  have hN_top : N = ⊤ := by
    by_contra hne
    let ψ := MulAction.toPermHom (alternatingGroup (Fin 5)) (alternatingGroup (Fin 5) ⧸ N)
    have hker_ne : ψ.ker ≠ ⊤ := by
      intro htop
      apply hne
      rw [eq_top_iff]
      intro g _
      have hgker : g ∈ ψ.ker := htop ▸ Subgroup.mem_top g
      let q1 : alternatingGroup (Fin 5) ⧸ N := QuotientGroup.mk 1
      have hact : g • q1 = q1 :=
        Equiv.Perm.congr_fun (MonoidHom.mem_ker.mp hgker) q1
      have hq : (QuotientGroup.mk g : alternatingGroup (Fin 5) ⧸ N) = QuotientGroup.mk 1 := by
        simpa [q1] using hact
      rw [QuotientGroup.eq, mul_one] at hq
      exact N.inv_mem_iff.mp hq
    have : IsSimpleGroup (alternatingGroup (Fin 5)) := alternatingGroup.isSimpleGroup (by simp)
    have hker_bot : ψ.ker = ⊥ :=
      (IsSimpleGroup.eq_bot_or_eq_top_of_normal ψ.ker).resolve_right hker_ne
    have hinj : Function.Injective ψ := (MonoidHom.ker_eq_bot_iff ψ).mp hker_bot
    have hd60 : 60 ∣ N.index.factorial := by
      have hd := Subgroup.card_dvd_of_injective ψ hinj
      rw [hA5_card, Nat.card_perm, ← Subgroup.index_eq_card] at hd
      exact hd
    have hd24 : 60 ∣ 24 := hd60.trans (Nat.factorial_dvd_factorial hidx_le4)
    exact absurd hd24 (by decide)
  have hA5_le : alternatingGroup (Fin 5) ≤ M' := by
    intro σ hσ
    have hmem : (⟨σ, hσ⟩ : alternatingGroup (Fin 5)) ∈ N := hN_top ▸ Subgroup.mem_top _
    exact hmem.1
  intro σ hσ
  have hφσ : φ σ ∈ alternatingGroup (Fin 5) := by
    rw [mem_alternatingGroup] at hσ ⊢
    change Perm.sign (Equiv.permCongr e σ) = 1
    rw [Perm.sign_permCongr, hσ]
  obtain ⟨τ, hτM, hτeq⟩ := hA5_le hφσ
  exact (φ.injective hτeq) ▸ hτM

/-- On a 6-element set `α`, a subgroup `M ≤ Perm α` with `¬ alternatingGroup α ≤ M` and
`5 ∣ Nat.card M` either fixes a point of `α` or is transitive with
`Nat.card (M ⊓ alternatingGroup α) = 60` and `Nat.card M ∣ 120`. -/
theorem deg_six_five_dvd_dichotomy {α : Type*} [Fintype α] [DecidableEq α]
    (hcard : Fintype.card α = 6) {M : Subgroup (Perm α)}
    (hnA : ¬ alternatingGroup α ≤ M) (h5 : 5 ∣ Nat.card M) :
    (∃ x : α, ∀ g ∈ M, g x = x) ∨
    (MulAction.IsPretransitive M α ∧
      Nat.card ↥(M ⊓ alternatingGroup α) = 60 ∧ Nat.card M ∣ 120) := by
  classical
  by_cases htr : MulAction.IsPretransitive M α
  · right
    have : MulAction.IsPretransitive M α := htr
    let e : α ≃ Fin 6 := Fintype.equivFinOfCardEq hcard
    let φ : Perm α ≃* Perm (Fin 6) := permCongrMulEquiv e
    let M' : Subgroup (Perm (Fin 6)) := M.map φ.toMonoidHom
    have hM'_card : Nat.card M' = Nat.card M := by
      let eqv : M ≃ M' := Equiv.ofBijective
        (fun g ↦ ⟨φ g.1, ⟨g.1, g.2, rfl⟩⟩)
        ⟨fun a b h ↦ Subtype.ext (φ.injective (congrArg Subtype.val h)),
         fun ⟨y, x, hx, hxy⟩ ↦ ⟨⟨x, hx⟩, Subtype.ext hxy⟩⟩
      exact (Nat.card_congr eqv).symm
    have hMA'_card : Nat.card ↥(M' ⊓ alternatingGroup (Fin 6)) =
        Nat.card ↥(M ⊓ alternatingGroup α) := by
      let eqv : ↥(M ⊓ alternatingGroup α) ≃ ↥(M' ⊓ alternatingGroup (Fin 6)) :=
        Equiv.ofBijective
          (fun g ↦ ⟨φ g.1, ⟨⟨g.1, g.2.1, rfl⟩, by
            have hsign := mem_alternatingGroup.mp g.2.2
            change φ g.1 ∈ alternatingGroup (Fin 6)
            rw [mem_alternatingGroup]
            change Perm.sign (Equiv.permCongr e g.1) = 1
            rw [Perm.sign_permCongr, hsign]⟩⟩)
          ⟨fun a b h ↦ Subtype.ext (φ.injective (congrArg Subtype.val h)),
           fun ⟨y, ⟨x, hxM, hxy⟩, hyA⟩ ↦ by
             have hxA : x ∈ alternatingGroup α := by
               have hsign := mem_alternatingGroup.mp (hxy ▸ hyA)
               rw [mem_alternatingGroup]
               change Perm.sign (Equiv.permCongr e x) = 1 at hsign
               rwa [Perm.sign_permCongr] at hsign
             exact ⟨⟨x, hxM, hxA⟩, Subtype.ext hxy⟩⟩
      exact (Nat.card_congr eqv).symm
    have hM'tr : MulAction.IsPretransitive M' (Fin 6) := by
      constructor; intro x y
      obtain ⟨⟨g, hg⟩, hgx⟩ := MulAction.exists_smul_eq M (e.symm x) (e.symm y)
      refine ⟨⟨φ g, ⟨g, hg, rfl⟩⟩, ?_⟩
      change e (g (e.symm x)) = y
      have : g (e.symm x) = e.symm y := hgx
      rw [this, e.apply_symm_apply]
    have hnoA' : ¬ alternatingGroup (Fin 6) ≤ M' := by
      intro hle; apply hnA; intro σ hσ
      have hφσ : φ σ ∈ alternatingGroup (Fin 6) := by
        rw [mem_alternatingGroup] at hσ ⊢
        change Perm.sign (Equiv.permCongr e σ) = 1
        rw [Perm.sign_permCongr, hσ]
      obtain ⟨τ, hτM, hτeq⟩ := hle hφσ
      exact (φ.injective hτeq) ▸ hτM
    have hnoStab : ∀ S : Finset (Fin 6),
        (S.card = 1 ∨ S.card = 2 ∨ S.card = 4 ∨ S.card = 5) →
        ¬ ∀ g ∈ M', ∀ x : Fin 6, x ∈ S ↔ g x ∈ S := by
      intro S hSc hstab
      have hne : S.Nonempty := Finset.card_pos.mp (by omega)
      have hneC : Sᶜ.Nonempty :=
        Finset.card_pos.mp (by rw [Finset.card_compl, Fintype.card_fin]; omega)
      obtain ⟨x, hx⟩ := hne
      obtain ⟨y, hy⟩ := hneC
      have : MulAction.IsPretransitive M' (Fin 6) := hM'tr
      obtain ⟨⟨g, hg⟩, hgx⟩ := MulAction.exists_smul_eq M' x y
      have hyS : y ∈ S := (hstab g hg x).mp hx |> fun h ↦ by rwa [show g x = y from hgx] at h
      exact (Finset.mem_compl.mp hy) hyS
    obtain ⟨_, hMA'60, _⟩ := deg_six_K_structure hnoA' (hM'_card ▸ h5) hnoStab
    refine ⟨htr, hMA'_card ▸ hMA'60, ?_⟩
    rw [← hM'_card]
    rcases card_inf_alternating_eq_or_two_mul M' with ⟨_, h⟩ | ⟨_, h⟩
    · rw [← h, hMA'60]; decide
    · rw [← h, hMA'60]
  · left
    obtain ⟨σ, hσM, hσcyc, hσcard⟩ :=
      exists_isCycle_of_prime_dvd_card_gt_half Nat.prime_five (by omega) h5
    have hfc : σ.supportᶜ.card = 1 := by rw [Finset.card_compl, hcard, hσcard]
    obtain ⟨x₀, hx₀_eq⟩ := Finset.card_eq_one.mp hfc
    have hx₀_fix : σ x₀ = x₀ :=
      Perm.notMem_support.mp (Finset.mem_compl.mp (hx₀_eq ▸ Finset.mem_singleton_self x₀))
    have hne_supp : ∀ y : α, y ≠ x₀ → y ∈ σ.support := fun y hy ↦ by
      by_contra hns
      have hmem : y ∈ σ.supportᶜ := Finset.mem_compl.mpr hns
      rw [hx₀_eq, Finset.mem_singleton] at hmem
      exact hy hmem
    refine ⟨x₀, fun g hg ↦ ?_⟩
    by_contra hne
    apply htr
    have hreach : ∀ y : α, ∃ m : M, m • x₀ = y := fun y ↦ by
      by_cases hy : y = x₀
      · subst hy; exact ⟨1, one_smul _ _⟩
      · have hgx : σ (g x₀) ≠ g x₀ := Perm.mem_support.mp (hne_supp (g x₀) hne)
        have hy' : σ y ≠ y := Perm.mem_support.mp (hne_supp y hy)
        obtain ⟨k, hk⟩ := hσcyc.sameCycle hgx hy'
        refine ⟨⟨σ, hσM⟩ ^ k * ⟨g, hg⟩, ?_⟩
        change (σ ^ k) (g x₀) = y
        exact hk
    constructor
    intro a b
    obtain ⟨m1, hm1⟩ := hreach a
    obtain ⟨m2, hm2⟩ := hreach b
    refine ⟨m2 * m1⁻¹, ?_⟩
    rw [mul_smul, ← hm1, inv_smul_smul, hm2]

/-- Construct `HasHomogeneousSubfactorPair n H K` from a `K`-invariant `Δ : Finset (Fin n)`
with `1 ≤ Δᶜ.card ≤ 5`, `5 ≤ Δ.card`, `Δᶜ.card < Δ.card`, and `A_Δ ≤ K|_Δ`. -/
theorem hasHomogeneousSubfactorPair_of_orbit_restrict_ge_right {n : ℕ} (hn : 3 ≤ n)
    {G H K : Subgroup (Perm (Fin n))} (hAG : alternatingGroup (Fin n) ≤ G)
    (hFact : (H.subgroupOf G).IsFactorization (K.subgroupOf G))
    {Δ : Finset (Fin n)} (hΔstab : ∀ σ ∈ K, ∀ x : Fin n, x ∈ Δ ↔ σ x ∈ Δ)
    (hSc1 : 1 ≤ Δᶜ.card) (hSc5 : Δᶜ.card ≤ 5)
    (hΔ5 : 5 ≤ Δ.card) (hlt : Δᶜ.card < Δ.card)
    (hA : alternatingGroup Δ ≤ (restrictStabHom Δ K hΔstab).range) :
    HasHomogeneousSubfactorPair n H K := by
  have hKstabS : ∀ g ∈ K, ∀ x : Fin n, x ∈ Δᶜ ↔ g x ∈ Δᶜ := fun g hg x ↦ by
    simp [hΔstab g hg x]
  have htr : ∀ (T : Finset (Fin n)) (hT : T = Δᶜᶜ)
      (hT1 hT2 : ∀ g ∈ K, ∀ x, x ∈ T ↔ g x ∈ T),
      alternatingGroup T ≤ (restrictStabHom T K hT1).range →
      alternatingGroup ↥(Δᶜᶜ) ≤ (restrictStabHom Δᶜᶜ K (hT ▸ hT2)).range := by
    rintro _ rfl _ _ h; exact h
  refine hasHomogeneousSubfactorPair_of_restrict_ge_right hn hAG hFact hSc1 hSc5 hKstabS
    (by rwa [compl_compl]) (by rwa [compl_compl]) ?_
  exact htr Δ (compl_compl Δ).symm hΔstab hΔstab hA

private lemma card_restrict_eq_of_compl_card_one {α : Type*} [Fintype α] [DecidableEq α]
    {K : Subgroup (Perm α)} {Δ : Finset α}
    (hΔstab : ∀ g ∈ K, ∀ x, x ∈ Δ ↔ g x ∈ Δ) (hcompl : Δᶜ.card = 1) :
    Function.Injective (restrictStabHom Δ K hΔstab) ∧
    (∀ g : K, Equiv.Perm.ofSubtype (restrictStabHom Δ K hΔstab g) = g.1) := by
  obtain ⟨x₀, hx₀⟩ := Finset.card_eq_one.mp hcompl
  have hfix : ∀ g : K, g.1 x₀ = x₀ := fun g ↦ by
    have hx₀_nΔ : x₀ ∉ Δ := Finset.mem_compl.mp (hx₀ ▸ Finset.mem_singleton_self x₀)
    have hgx₀_nΔ : g.1 x₀ ∉ Δ := fun h ↦ hx₀_nΔ ((hΔstab g.1 g.2 x₀).mpr h)
    have hmem : g.1 x₀ ∈ Δᶜ := Finset.mem_compl.mpr hgx₀_nΔ
    rwa [hx₀, Finset.mem_singleton] at hmem
  have hof : ∀ g : K, Equiv.Perm.ofSubtype (restrictStabHom Δ K hΔstab g) = g.1 := fun g ↦ by
    ext x
    by_cases hx : x ∈ Δ
    · rw [Perm.ofSubtype_apply_of_mem _ hx]; rfl
    · have hx_eq : x = x₀ := by
        have hmem : x ∈ Δᶜ := Finset.mem_compl.mpr hx
        rwa [hx₀, Finset.mem_singleton] at hmem
      subst hx_eq
      rw [Perm.ofSubtype_apply_of_not_mem _ hx, hfix g]
  refine ⟨fun a b hab ↦ ?_, hof⟩
  apply Subtype.ext
  rw [← hof a, ← hof b, hab]

/-- Degree-7 case of the Liebeck–Praeger–Saxl alternating factorization theorem: every
factorization `G = H K` with `A_7 ≤ G ≤ S_7`, neither factor containing `A_7`, and `H` solvable
gives a homogeneous subfactor pair. -/
theorem lps_alternating_deg_seven
    {G H K : Subgroup (Perm (Fin 7))} (hAG : alternatingGroup (Fin 7) ≤ G)
    (hHG : H ≤ G) (hKG : K ≤ G)
    (hFact : (H.subgroupOf G).IsFactorization (K.subgroupOf G))
    (hnoH : ¬ alternatingGroup (Fin 7) ≤ H)
    (hnoK : ¬ alternatingGroup (Fin 7) ≤ K)
    (hSolv : Group.IsSolvable H) :
    HasHomogeneousSubfactorPair 7 H K := by
  classical
  have h2520 : 2520 ∣ Nat.card H * Nat.card K := by
    have h := half_factorial_dvd_mul_card_of_factorization (by decide) hAG hHG hKG hFact
    simpa [Nat.factorial] using h
  have h7_or : 7 ∣ Nat.card H ∨ 7 ∣ Nat.card K :=
    prime_dvd_card_or_of_factorization (by decide) hAG hHG hKG hFact (by decide) (by decide)
  rcases h7_or with h7H | h7K
  · -- Case 1: `7 ∣ |H|`
    obtain ⟨σ7, hσ7H, hσ7cyc, hσ7card⟩ :=
      exists_isCycle_of_prime_dvd_card_gt_half (by decide : Nat.Prime 7) (by decide) h7H
    have hHtr : MulAction.IsPretransitive H (Fin 7) :=
      isPretransitive_of_isCycle_support_card_eq hσ7H hσ7cyc (by simpa using hσ7card)
    have hH_dvd42 : Nat.card H ∣ 42 := by
      have h := card_dvd_prime_mul_pred_of_isPretransitive_of_isSolvable hHtr hSolv
        (by decide : Nat.Prime 7) (by simp)
      simpa using h
    have hHA_dvd21 : Nat.card ↥(H ⊓ alternatingGroup (Fin 7)) ∣ 21 := by
      rcases card_dvd_42_or_eq_168_of_transitive_seven (by simp) hHtr hnoH with
        ⟨_, h21⟩ | ⟨h168, _⟩
      · exact h21
      · exfalso
        have hle : Nat.card H ≤ 42 := Nat.le_of_dvd (by decide) hH_dvd42
        omega
    have h60K : 60 ∣ Nat.card K := by
      obtain ⟨c, hc⟩ := h2520
      obtain ⟨d, hd⟩ := hH_dvd42
      refine ⟨c * d, ?_⟩
      have h1 : 42 * Nat.card K = 42 * (60 * (c * d)) := by
        calc 42 * Nat.card K = Nat.card H * d * Nat.card K := by rw [← hd]
          _ = Nat.card H * Nat.card K * d := by ring
          _ = 2520 * c * d := by rw [hc]
          _ = 42 * (60 * (c * d)) := by ring
      omega
    have h5K : 5 ∣ Nat.card K := dvd_trans (by decide : 5 ∣ 60) h60K
    have h3K : 3 ∣ Nat.card K := dvd_trans (by decide : 3 ∣ 60) h60K
    have hK_ntr : ¬ MulAction.IsPretransitive K (Fin 7) := by
      intro hKtr
      rcases card_dvd_42_or_eq_168_of_transitive_seven (by simp) hKtr hnoK with
        ⟨h42, _⟩ | ⟨h168, _⟩
      · exact absurd (h5K.trans h42) (by decide)
      · exact absurd (h168 ▸ h5K) (by decide)
    obtain ⟨Δ, hΔstab, h5le, hΔprim, h5ran⟩ :=
      exists_orbit_primitive_of_prime_dvd_card_gt_half Nat.prime_five (by decide) h5K
    have hΔ_lt7 : Δ.card < 7 := by
      by_contra hge
      have h7 : Δ.card = 7 := by
        have := Finset.card_le_univ Δ; rw [Fintype.card_fin] at this; omega
      have huniv : Δ = Finset.univ := Finset.eq_univ_of_card Δ (by simpa using h7)
      apply hK_ntr; constructor; intro x y
      have : MulAction.IsPretransitive (restrictStabHom Δ K hΔstab).range Δ :=
        hΔprim.toIsPretransitive
      obtain ⟨⟨_, ⟨g, rfl⟩⟩, hgx⟩ :=
        MulAction.exists_smul_eq (restrictStabHom Δ K hΔstab).range
          (⟨x, huniv ▸ Finset.mem_univ x⟩ : Δ) (⟨y, huniv ▸ Finset.mem_univ y⟩ : Δ)
      exact ⟨g, congrArg Subtype.val hgx⟩
    have hΔ_cases : Δ.card = 5 ∨ Δ.card = 6 := by omega
    rcases hΔ_cases with hΔ5 | hΔ6
    · -- Subcase 1a: `Δ.card = 5`, `Δᶜ` has size `2`
      have hSc2 : Δᶜ.card = 2 := by rw [Finset.card_compl, Fintype.card_fin, hΔ5]
      have h3ran : 3 ∣ Nat.card (restrictStabHom Δ K hΔstab).range := by
        have hd := card_dvd_card_restrict_mul_factorial_compl hΔstab
        rw [hSc2] at hd
        exact (show Nat.Coprime 3 2 by decide).dvd_of_dvd_mul_right (h3K.trans hd)
      have hA5 : alternatingGroup Δ ≤ (restrictStabHom Δ K hΔstab).range :=
        alternatingGroup_le_of_fifteen_dvd_card_five (by rw [Fintype.card_coe, hΔ5]) h5ran h3ran
      exact hasHomogeneousSubfactorPair_of_orbit_restrict_ge_right (by decide) hAG hFact hΔstab
        (by omega) (by omega) (by omega) (by omega) hA5
    · -- Subcase 1b: `Δ.card = 6`, `Δᶜ` has size `1`
      have hSc1 : Δᶜ.card = 1 := by rw [Finset.card_compl, Fintype.card_fin, hΔ6]
      let φ := restrictStabHom Δ K hΔstab
      by_cases hA6 : alternatingGroup Δ ≤ φ.range
      · exact hasHomogeneousSubfactorPair_of_orbit_restrict_ge_right (by decide) hAG hFact hΔstab
          (by omega) (by omega) (by omega) (by omega) hA6
      · exfalso
        have ⟨hφ_inj, hof⟩ := card_restrict_eq_of_compl_card_one hΔstab hSc1
        have hM_card : Nat.card φ.range = Nat.card K :=
          (Nat.card_congr (Equiv.ofBijective (fun g : K ↦ (⟨φ g, ⟨g, rfl⟩⟩ : φ.range))
            ⟨fun a b h ↦ hφ_inj (congrArg Subtype.val h),
             fun ⟨y, x, hxy⟩ ↦ ⟨x, Subtype.ext hxy⟩⟩)).symm
        have hMA_card : Nat.card ↥(φ.range ⊓ alternatingGroup Δ) =
            Nat.card ↥(K ⊓ alternatingGroup (Fin 7)) := by
          let eqv : ↥(K ⊓ alternatingGroup (Fin 7)) ≃ ↥(φ.range ⊓ alternatingGroup Δ) :=
            Equiv.ofBijective
              (fun g ↦ ⟨φ ⟨g.1, g.2.1⟩, ⟨⟨⟨g.1, g.2.1⟩, rfl⟩, by
                have hs := mem_alternatingGroup.mp g.2.2
                change φ ⟨g.1, g.2.1⟩ ∈ alternatingGroup Δ
                rw [mem_alternatingGroup, ← Perm.sign_ofSubtype, hof ⟨g.1, g.2.1⟩, hs]⟩⟩)
              ⟨fun a b h ↦ Subtype.ext
                 (congrArg (fun z : K ↦ z.1)
                   (hφ_inj (congrArg (fun z : ↥(φ.range ⊓ alternatingGroup Δ) ↦ z.1) h))),
               fun ⟨y, ⟨g, hgy⟩, hyA⟩ ↦ by
                 have hgA : g.1 ∈ alternatingGroup (Fin 7) := by
                   rw [mem_alternatingGroup, ← hof g, Perm.sign_ofSubtype, hgy]
                   exact mem_alternatingGroup.mp hyA
                 exact ⟨⟨g.1, g.2, hgA⟩, Subtype.ext hgy⟩⟩
          exact (Nat.card_congr eqv).symm
        rcases deg_six_five_dvd_dichotomy (by rw [Fintype.card_coe, hΔ6]) hA6 h5ran with
          ⟨x, hxfix⟩ | ⟨_, hMA60, hM120⟩
        · have : MulAction.IsPretransitive φ.range Δ := hΔprim.toIsPretransitive
          have : Nontrivial Δ :=
            Fintype.one_lt_card_iff_nontrivial.mp (by rw [Fintype.card_coe, hΔ6]; decide)
          obtain ⟨y, hyx⟩ := exists_ne x
          obtain ⟨⟨g, hg⟩, hgx⟩ := MulAction.exists_smul_eq φ.range x y
          exact hyx (hgx.symm.trans (hxfix g hg))
        · have hKA60 : Nat.card ↥(K ⊓ alternatingGroup (Fin 7)) = 60 := hMA_card ▸ hMA60
          have hK120 : Nat.card K ∣ 120 := hM_card ▸ hM120
          by_cases hGA : G ≤ alternatingGroup (Fin 7)
          · have hHA_eq : H ⊓ alternatingGroup (Fin 7) = H :=
              inf_eq_left.mpr (hHG.trans hGA)
            have hKA_eq : K ⊓ alternatingGroup (Fin 7) = K :=
              inf_eq_left.mpr (hKG.trans hGA)
            have hHle21 : Nat.card H ≤ 21 := by
              rw [← hHA_eq]; exact Nat.le_of_dvd (by decide) hHA_dvd21
            have hKeq60 : Nat.card K = 60 := by rw [← hKA_eq]; exact hKA60
            have hle : 2520 ≤ Nat.card H * Nat.card K :=
              Nat.le_of_dvd (Nat.mul_pos Nat.card_pos Nat.card_pos) h2520
            nlinarith
          · have hG_card : Nat.card G = 5040 := by
              rcases card_inf_alternating_eq_or_two_mul G with ⟨hle, _⟩ | ⟨_, h2⟩
              · exact absurd hle hGA
              · have hGA_eq : G ⊓ alternatingGroup (Fin 7) = alternatingGroup (Fin 7) :=
                  inf_eq_right.mpr hAG
                have h7f : (7 : ℕ).factorial / 2 = 2520 := by decide
                rw [hGA_eq, card_alternatingGroup_fin (by decide), h7f] at h2
                omega
            have hG_top : G = ⊤ := by
              refine Subgroup.eq_top_of_card_eq G ?_
              rw [hG_card, Nat.card_perm, Nat.card_fin]; decide
            have hmul := card_mul_card_inf_of_factorization hHG hKG hFact
            rw [hG_card] at hmul
            have hHle42 : Nat.card H ≤ 42 := Nat.le_of_dvd (by decide) hH_dvd42
            have hKle120 : Nat.card K ≤ 120 := Nat.le_of_dvd (by decide) hK120
            have hinf_pos : 1 ≤ Nat.card ↥(H ⊓ K) := Nat.card_pos
            have hH42 : Nat.card H = 42 := by nlinarith
            have hK120_eq : Nat.card K = 120 := by nlinarith
            have hHK_card1 : Nat.card ↥(H ⊓ K) = 1 := by nlinarith
            have hHK_bot : H.subgroupOf G ⊓ K.subgroupOf G = ⊥ := by
              rw [eq_bot_iff]; rintro ⟨g, hgG⟩ ⟨hgH, hgK⟩
              have hcard_eq : Nat.card ↥(H ⊓ K) = 1 := hHK_card1
              have hsub : Subsingleton ↥(H ⊓ K) := (Nat.card_eq_one_iff_unique.mp hcard_eq).1
              have h1 : (⟨g, ⟨hgH, hgK⟩⟩ : ↥(H ⊓ K)) = 1 := Subsingleton.elim _ _
              exact Subtype.ext (congrArg (fun z : ↥(H ⊓ K) ↦ z.1) h1)
            have : Fintype H := Fintype.ofFinite H
            have : Fintype K := Fintype.ofFinite K
            obtain ⟨a, ha_ord⟩ := exists_prime_orderOf_dvd_card 3 (G := H)
              (by rw [← Nat.card_eq_fintype_card, hH42]; decide)
            obtain ⟨b, hb_ord⟩ := exists_prime_orderOf_dvd_card 3 (G := K)
              (by rw [← Nat.card_eq_fintype_card, hK120_eq]; decide)
            have ha3 : orderOf a.1 = 3 := by rwa [Subgroup.orderOf_coe]
            have hb3 : orderOf b.1 = 3 := by rwa [Subgroup.orderOf_coe]
            have ha_ct : a.1.cycleType = Multiset.replicate 2 3 := by
              obtain ⟨m, hm1, hms, hct⟩ :=
                cycleType_eq_replicate_of_orderOf_eq_prime (by decide : Nat.Prime 3) ha3
              have hle7 : a.1.support.card ≤ 7 := by
                simpa using Finset.card_le_univ a.1.support
              have hm_cases : m = 1 ∨ m = 2 := by omega
              rcases hm_cases with rfl | rfl
              · exfalso
                have hcyc : a.1.IsCycle := Perm.card_cycleType_eq_one.mp (by rw [hct]; rfl)
                have hHprim : MulAction.IsPreprimitive H (Fin 7) := by
                  have : MulAction.IsPretransitive H (Fin 7) := hHtr
                  exact isPreprimitive_of_prime_dvd_card_gt_half (by decide : Nat.Prime 7)
                    (by decide) h7H
                exact hnoH (TauCeti.alternatingGroup_le_of_isPreprimitive_of_isCycle_mem hHprim
                  (by decide : Nat.Prime 3) (by rw [Nat.card_fin]; decide) hcyc (by omega) a.2)
              · exact hct
            have hb_ct : b.1.cycleType = Multiset.replicate 2 3 := by
              obtain ⟨m, hm1, hms, hct⟩ :=
                cycleType_eq_replicate_of_orderOf_eq_prime (by decide : Nat.Prime 3) hb3
              have hle7 : b.1.support.card ≤ 7 := by
                simpa using Finset.card_le_univ b.1.support
              have hm_cases : m = 1 ∨ m = 2 := by omega
              rcases hm_cases with rfl | rfl
              · exfalso
                have hord_φ : orderOf (φ b) = 3 := by
                  have hinj_ord : orderOf (φ b) = orderOf b :=
                    orderOf_injective φ hφ_inj b
                  rwa [hb_ord] at hinj_ord
                obtain ⟨m', hm'1, hm's, hct'⟩ :=
                  cycleType_eq_replicate_of_orderOf_eq_prime (by decide : Nat.Prime 3) hord_φ
                have hsupp_eq : (φ b).support.card = b.1.support.card := by
                  refine Finset.card_bij (fun (x : Δ) _ ↦ x.1) ?_ ?_ ?_
                  · intro x hx
                    rw [Perm.mem_support] at hx ⊢
                    exact fun h ↦ hx (Subtype.ext h)
                  · intro x _ y _ hxy; exact Subtype.ext hxy
                  · intro y hy
                    have hyΔ : y ∈ Δ := by
                      by_contra hnΔ
                      have hfix : b.1 y = y := by
                        rw [← hof b, Perm.ofSubtype_apply_of_not_mem _ hnΔ]
                      exact Perm.mem_support.mp hy hfix
                    refine ⟨⟨y, hyΔ⟩, ?_, rfl⟩
                    rw [Perm.mem_support] at hy ⊢
                    exact fun h ↦ hy (congrArg Subtype.val h)
                have hm'1_eq : m' = 1 := by omega
                subst hm'1_eq
                have hcyc' : (φ b).IsCycle := Perm.card_cycleType_eq_one.mp (by rw [hct']; rfl)
                exact hA6 (TauCeti.alternatingGroup_le_of_isPreprimitive_of_isCycle_mem hΔprim
                  (by decide : Nat.Prime 3)
                  (by rw [Nat.card_eq_fintype_card, Fintype.card_coe, hΔ6])
                  hcyc' (by omega) ⟨b, rfl⟩)
              · exact hct
            have hconj_S7 : IsConj a.1 b.1 :=
              Perm.isConj_iff_cycleType_eq.mpr (ha_ct.trans hb_ct.symm)
            rw [isConj_iff] at hconj_S7
            obtain ⟨c, hc⟩ := hconj_S7
            have hconj_G : IsConj (⟨a.1, hHG a.2⟩ : G) ⟨b.1, hKG b.2⟩ := by
              rw [isConj_iff]
              exact ⟨⟨c, hG_top ▸ Subgroup.mem_top c⟩, Subtype.ext hc⟩
            have ha_ne1 : (⟨a.1, hHG a.2⟩ : G) ≠ 1 := by
              intro h
              have h1 : a.1 = 1 := congrArg (fun z : G ↦ z.1) h
              rw [h1, orderOf_one] at ha3
              omega
            exact not_isConj_of_isFactorization_inf_eq_bot hFact hHK_bot a.2 b.2 ha_ne1 hconj_G
  · -- Case 2: `7 ∣ |K|`
    obtain ⟨σ7, hσ7K, hσ7cyc, hσ7card⟩ :=
      exists_isCycle_of_prime_dvd_card_gt_half (by decide : Nat.Prime 7) (by decide) h7K
    have hKtr : MulAction.IsPretransitive K (Fin 7) :=
      isPretransitive_of_isCycle_support_card_eq hσ7K hσ7cyc (by simpa using hσ7card)
    have hK_dvd168 : Nat.card K ∣ 168 := by
      rcases card_dvd_42_or_eq_168_of_transitive_seven (by simp) hKtr hnoK with
        ⟨h42, _⟩ | ⟨h168, _⟩
      · exact h42.trans (by decide)
      · rw [h168]
    have h15H : 15 ∣ Nat.card H := by
      obtain ⟨c, hc⟩ := h2520
      obtain ⟨d, hd⟩ := hK_dvd168
      refine ⟨c * d, ?_⟩
      have h1 : 168 * Nat.card H = 168 * (15 * (c * d)) := by
        calc 168 * Nat.card H = Nat.card H * (Nat.card K * d) := by rw [← hd]; ring
          _ = Nat.card H * Nat.card K * d := by ring
          _ = 2520 * c * d := by rw [hc]
          _ = 168 * (15 * (c * d)) := by ring
      omega
    have h5H : 5 ∣ Nat.card H := dvd_trans (by decide : 5 ∣ 15) h15H
    have h3H : 3 ∣ Nat.card H := dvd_trans (by decide : 3 ∣ 15) h15H
    exfalso
    obtain ⟨Δ, hΔstab, _, _, hcases⟩ :=
      solvable_orbit_of_prime_gt_half hSolv Nat.prime_five (by decide) (by decide) h5H
    rcases hcases with ⟨hΔ5, hran20⟩ | ⟨m, hm2, _, hm6, _⟩
    · have hd := card_dvd_card_restrict_mul_factorial_compl hΔstab
      have hSc2 : Δᶜ.card.factorial = 2 := by rw [Finset.card_compl, Fintype.card_fin, hΔ5]; rfl
      rw [hSc2] at hd
      have hH40 : Nat.card H ∣ 40 := hd.trans (Nat.mul_dvd_mul_right hran20 2)
      exact absurd (h3H.trans hH40) (by decide)
    · by_cases hm3 : 3 ≤ m
      · have : 2 ^ 3 ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hm3; omega
      · have : m = 2 := by omega
        subst this; omega

end DegreeSeven

end Equiv.Perm
