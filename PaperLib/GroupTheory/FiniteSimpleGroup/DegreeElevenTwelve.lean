module

public import PaperLib.GroupTheory.FiniteSimpleGroup.DegreeNineTen

import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
import TauCeti.GroupTheory.Perm.Jordan

/-!
# Degrees 11 and 12 of the LPS Alternating Factorization Theorem

Proves the $n = 11$ and $n = 12$ cases of `Equiv.Perm.lps_alternating_factorization` along with
shared Dedekind-kernel helpers reused in $n = 13$, showing that every factorization $G = H K$ of
$A_n \le G \le S_n$ ($n \in \{11, 12\}$) with $A_n \not\le K$ and $H$ solvable satisfies
`Equiv.Perm.HasHomogeneousSubfactorPair n H K`.

## Main declarations

- `Equiv.Perm.permCongrMulEquivMid`, `Equiv.Perm.permCongrMulEquivMid_apply`,
  `Equiv.Perm.permCongrMulEquivMid_symm_apply`: group isomorphism `Perm α ≃* Perm β` from
  an equivalence `α ≃ β`, with evaluation lemmas.
- `Equiv.Perm.not_prime_pow_of_two_primes`, `Equiv.Perm.not_eq_two_pow_of_odd_prime_dvd`:
  arithmetic obstructions ruling out prime powers and powers of `2`.
- `Equiv.Perm.two_mul_card_inf_finsetStab_ge`: lower bound
  `|S|! * |Sᶜ|! ≤ 2 * |G ⊓ finsetStab S|` when `A_n ≤ G`.
- `Equiv.Perm.card_finsetStab_dvd_120_of_alt_suborbit`: Dedekind-kernel bound `|K_S| ∣ 120` when
  `K_S` stabilizes a disjoint suborbit `Ω` with `A_Ω ≤ K_S|_Ω` and `|(S ∪ Ω)ᶜ| ≤ 3`.
- `Equiv.Perm.lift_alt_suborbit_from_equiv`: lifts an alternating-containing suborbit back across
  `e : ↥(Sᶜ) ≃ Fin m`.
- `Equiv.Perm.lps_alternating_deg_eleven`, `Equiv.Perm.lps_alternating_deg_twelve`: the `n = 11`
  and `n = 12` cases of the Liebeck–Praeger–Saxl alternating factorization theorem.
-/

@[expose] public section

namespace Equiv.Perm

section DegreeElevenTwelve

/-- Multiplicative equivalence `Perm α ≃* Perm β` induced by an equivalence `e : α ≃ β`. -/
def permCongrMulEquivMid {α β : Type*} (e : α ≃ β) : Perm α ≃* Perm β where
  toEquiv := Equiv.permCongr e
  map_mul' σ τ := Equiv.permCongr_mul e σ τ

/-- Evaluation of `permCongrMulEquivMid e` on a permutation `σ : Perm α`. -/
@[simp, grind =] theorem permCongrMulEquivMid_apply {α β : Type*} (e : α ≃ β) (σ : Perm α) :
    permCongrMulEquivMid e σ = Equiv.permCongr e σ :=
  rfl

/-- Evaluation of `(permCongrMulEquivMid e).symm` on a permutation `τ : Perm β`. -/
@[simp, grind =] theorem permCongrMulEquivMid_symm_apply {α β : Type*} (e : α ≃ β) (τ : Perm β) :
    (permCongrMulEquivMid e).symm τ = Equiv.permCongr e.symm τ :=
  rfl

/-- A natural number divisible by two distinct primes `p` and `q` is not a prime power `r ^ m`
with `1 ≤ m`. -/
theorem not_prime_pow_of_two_primes {n p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q)
    (hpn : p ∣ n) (hqn : q ∣ n) : ¬ ∃ r m : ℕ, r.Prime ∧ 1 ≤ m ∧ n = r ^ m := by
  rintro ⟨r, m, hr, _, rfl⟩
  have h1 := (Nat.prime_dvd_prime_iff_eq hp hr).mp (hp.dvd_of_dvd_pow hpn)
  have h2 := (Nat.prime_dvd_prime_iff_eq hq hr).mp (hq.dvd_of_dvd_pow hqn)
  exact hne (h1.trans h2.symm)

/-- A natural number divisible by an odd prime `p` is not a power of `2`. -/
theorem not_eq_two_pow_of_odd_prime_dvd {n p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hpn : p ∣ n) : ¬ ∃ m : ℕ, n = 2 ^ m := by
  rintro ⟨m, rfl⟩
  exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow hpn))

/-- Any finite type `α` with `5 ≤ Fintype.card α` admits a `5`-cycle in `alternatingGroup α`. -/
private theorem exists_five_cycle_mem_alternatingGroup {α : Type*} [Fintype α] [DecidableEq α]
    (hcard : 5 ≤ Fintype.card α) :
    ∃ σ ∈ alternatingGroup α, σ.IsCycle ∧ σ.support.card = 5 := by
  classical
  let e : Fin (Fintype.card α) ≃ α := (Fintype.equivFin α).symm
  let a : α := e ⟨0, by omega⟩
  let b : α := e ⟨1, by omega⟩
  let c : α := e ⟨2, by omega⟩
  let d : α := e ⟨3, by omega⟩
  let f : α := e ⟨4, by omega⟩
  have hab : a ≠ b := fun h ↦ by have := congrArg Fin.val (e.injective h); simp at this
  have hac : a ≠ c := fun h ↦ by have := congrArg Fin.val (e.injective h); simp at this
  have had : a ≠ d := fun h ↦ by have := congrArg Fin.val (e.injective h); simp at this
  have haf : a ≠ f := fun h ↦ by have := congrArg Fin.val (e.injective h); simp at this
  have hbc : b ≠ c := fun h ↦ by have := congrArg Fin.val (e.injective h); simp at this
  have hbd : b ≠ d := fun h ↦ by have := congrArg Fin.val (e.injective h); simp at this
  have hbf : b ≠ f := fun h ↦ by have := congrArg Fin.val (e.injective h); simp at this
  have hcd : c ≠ d := fun h ↦ by have := congrArg Fin.val (e.injective h); simp at this
  have hcf : c ≠ f := fun h ↦ by have := congrArg Fin.val (e.injective h); simp at this
  have hdf : d ≠ f := fun h ↦ by have := congrArg Fin.val (e.injective h); simp at this
  let σ : Perm α := Equiv.swap a b * Equiv.swap b c * Equiv.swap c d * Equiv.swap d f
  have hσA : σ ∈ alternatingGroup α := by
    rw [mem_alternatingGroup]
    simp [σ, Perm.sign_swap hab, Perm.sign_swap hbc, Perm.sign_swap hcd, Perm.sign_swap hdf]
  have hσa : σ a = b := by
    simp [σ, Equiv.swap_apply_of_ne_of_ne, had, haf, hac, hab]
  have hσb : σ b = c := by
    simp [σ, Equiv.swap_apply_of_ne_of_ne, hbd, hbf, hbc, hac.symm, hbc.symm]
  have hσc : σ c = d := by
    simp [σ, Equiv.swap_apply_of_ne_of_ne, hcd, hcf, hbd.symm, hcd.symm, had.symm]
  have hσd : σ d = f := by
    simp [σ, Equiv.swap_apply_of_ne_of_ne, hcf.symm, hdf.symm, hbf.symm, haf.symm]
  have hσf : σ f = a := by
    simp [σ]
  have hσfix : ∀ x : α, x ≠ a → x ≠ b → x ≠ c → x ≠ d → x ≠ f → σ x = x :=
    fun x hxa hxb hxc hxd hxf ↦ by
      simp [σ, Equiv.swap_apply_of_ne_of_ne, hxa, hxb, hxc, hxd, hxf]
  have hsupp : σ.support = {a, b, c, d, f} := by
    ext x
    simp only [Perm.mem_support, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hx; by_contra h; push Not at h
      exact hx (hσfix x h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2)
    · rintro (rfl | rfl | rfl | rfl | rfl)
      · rw [hσa]; exact hab.symm
      · rw [hσb]; exact hbc.symm
      · rw [hσc]; exact hcd.symm
      · rw [hσd]; exact hdf.symm
      · rw [hσf]; exact haf
  have hcard5 : σ.support.card = 5 := by
    rw [hsupp, Finset.card_insert_of_notMem (by simp [hab, hac, had, haf]),
      Finset.card_insert_of_notMem (by simp [hbc, hbd, hbf]),
      Finset.card_insert_of_notMem (by simp [hcd, hcf]),
      Finset.card_insert_of_notMem (by simp [hdf]), Finset.card_singleton]
  have hcyc : σ.IsCycle := by
    refine ⟨a, by rw [hσa]; exact hab.symm, fun y hy ↦ ?_⟩
    have hy' : y ∈ ({a, b, c, d, f} : Finset α) := hsupp ▸ Perm.mem_support.mpr hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy'
    rcases hy' with rfl | rfl | rfl | rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, by simpa using hσa⟩
    · exact ⟨2, by change σ (σ a) = c; rw [hσa, hσb]⟩
    · exact ⟨3, by change σ (σ (σ a)) = d; rw [hσa, hσb, hσc]⟩
    · exact ⟨4, by change σ (σ (σ (σ a))) = f; rw [hσa, hσb, hσc, hσd]⟩
  exact ⟨σ, hσA, hcyc, hcard5⟩

/-- Any non-identity permutation with support of size `≤ 3` is a `2`-cycle or a `3`-cycle. -/
private theorem isCycle_of_card_support_eq_two_or_three {α : Type*} [Fintype α] [DecidableEq α]
    {σ : Perm α} (h1 : σ ≠ 1) (hle : σ.support.card ≤ 3) :
    σ.IsCycle ∧ (σ.support.card = 2 ∨ σ.support.card = 3) := by
  have hex : ∃ a : α, σ a ≠ a := by
    by_contra hall; push Not at hall
    exact h1 (Equiv.ext hall)
  obtain ⟨a, ha⟩ := hex
  let b : α := σ a
  have hba : b ≠ a := ha
  have hb : σ b ≠ b := fun h ↦ hba (σ.injective h)
  have hsub2 : ({a, b} : Finset α) ⊆ σ.support := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact Perm.mem_support.mpr ha
    · exact Perm.mem_support.mpr hb
  have hge2 : 2 ≤ σ.support.card := by
    have h2 : ({a, b} : Finset α).card = 2 := by
      rw [Finset.card_pair hba.symm]
    exact h2 ▸ Finset.card_le_card hsub2
  have hor : σ.support.card = 2 ∨ σ.support.card = 3 := by omega
  refine ⟨?_, hor⟩
  rcases hor with hc2 | hc3
  · have heq : ({a, b} : Finset α) = σ.support :=
      Finset.eq_of_subset_of_card_le hsub2 (by rw [Finset.card_pair hba.symm, hc2])
    refine ⟨a, ha, fun y hy ↦ ?_⟩
    have hy' : y ∈ ({a, b} : Finset α) := heq ▸ Perm.mem_support.mpr hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy'
    rcases hy' with rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, by simp [b]⟩
  · let c : α := σ b
    have hcb : c ≠ b := hb
    have hca : c ≠ a := by
      intro hba'
      have hcard_lt : ({a, b} : Finset α).card < σ.support.card := by
        rw [Finset.card_pair hba.symm, hc3]; omega
      obtain ⟨d, hd_supp, hd_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard_lt
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hd_not
      have hd : σ d ≠ d := Perm.mem_support.mp hd_supp
      have hσd_supp : σ d ∈ σ.support :=
        Perm.mem_support.mpr fun h ↦ hd (σ.injective h)
      have hσd_ne_b : σ d ≠ b := fun h ↦ hd_not.1 (σ.injective h)
      have hσd_ne_a : σ d ≠ a := fun h ↦ hd_not.2 (σ.injective (h.trans hba'.symm))
      have hsub4 : ({a, b, d, σ d} : Finset α) ⊆ σ.support := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl
        · exact Perm.mem_support.mpr ha
        · exact Perm.mem_support.mpr hb
        · exact hd_supp
        · exact hσd_supp
      have hc4 : ({a, b, d, σ d} : Finset α).card = 4 := by
        rw [Finset.card_insert_of_notMem (by simp [hba.symm, Ne.symm hd_not.1, hσd_ne_a.symm]),
          Finset.card_insert_of_notMem (by simp [Ne.symm hd_not.2, hσd_ne_b.symm]),
          Finset.card_insert_of_notMem (by simp [hd.symm]), Finset.card_singleton]
      have := Finset.card_le_card hsub4
      omega
    have hc_supp : c ∈ σ.support := Perm.mem_support.mpr fun h ↦ hcb (σ.injective h)
    have hsub3 : ({a, b, c} : Finset α) ⊆ σ.support := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact Perm.mem_support.mpr ha
      · exact Perm.mem_support.mpr hb
      · exact hc_supp
    have hc3' : ({a, b, c} : Finset α).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hba.symm, hca.symm]),
        Finset.card_insert_of_notMem (by simp [hcb.symm]), Finset.card_singleton]
    have heq : ({a, b, c} : Finset α) = σ.support :=
      Finset.eq_of_subset_of_card_le hsub3 (by rw [hc3', hc3])
    refine ⟨a, ha, fun y hy ↦ ?_⟩
    have hy' : y ∈ ({a, b, c} : Finset α) := heq ▸ Perm.mem_support.mpr hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy'
    rcases hy' with rfl | rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, by simp [b]⟩
    · exact ⟨2, by change σ (σ a) = c; rfl⟩

/-- Lower bound `|S|! * |Sᶜ|! ≤ 2 * |G ⊓ finsetStab S|` whenever `alternatingGroup (Fin n) ≤ G`. -/
theorem two_mul_card_inf_finsetStab_ge {n : ℕ}
    {G : Subgroup (Perm (Fin n))} (hAG : alternatingGroup (Fin n) ≤ G) (S : Finset (Fin n)) :
    S.card.factorial * Sᶜ.card.factorial ≤ 2 * Nat.card ↥(G ⊓ finsetStab S) := by
  let eqv : finsetStab S ≃ Perm S × Perm ↥(Sᶜ) :=
    { toFun := fun g ↦
        (restrictStabHom S (finsetStab S) (fun _ h ↦ h) g,
         restrictStabHom Sᶜ (finsetStab S) (fun _ h x ↦ by simp [h x]) g)
      invFun := fun p ↦
        ⟨Perm.ofSubtype p.1 * Perm.ofSubtype p.2, fun x ↦ by
          by_cases hx : x ∈ S
          · have hxC : x ∉ Sᶜ := by simpa using hx
            have h2 : Perm.ofSubtype p.2 x = x := Perm.ofSubtype_apply_of_not_mem p.2 hxC
            have h1 : (Perm.ofSubtype p.1 * Perm.ofSubtype p.2) x = (p.1 ⟨x, hx⟩).1 := by
              change Perm.ofSubtype p.1 (Perm.ofSubtype p.2 x) = _
              rw [h2, Perm.ofSubtype_apply_of_mem p.1 hx]
            rw [h1]; exact ⟨fun _ ↦ (p.1 ⟨x, hx⟩).2, fun _ ↦ hx⟩
          · have hxC : x ∈ Sᶜ := Finset.mem_compl.mpr hx
            have h2 : Perm.ofSubtype p.2 x = (p.2 ⟨x, hxC⟩).1 :=
              Perm.ofSubtype_apply_of_mem p.2 hxC
            have h2nS : (p.2 ⟨x, hxC⟩).1 ∉ S := Finset.mem_compl.mp (p.2 ⟨x, hxC⟩).2
            have h1 : (Perm.ofSubtype p.1 * Perm.ofSubtype p.2) x = (p.2 ⟨x, hxC⟩).1 := by
              change Perm.ofSubtype p.1 (Perm.ofSubtype p.2 x) = _
              rw [h2, Perm.ofSubtype_apply_of_not_mem p.1 h2nS]
            rw [h1]; exact ⟨fun h ↦ (hx h).elim, fun h ↦ (h2nS h).elim⟩⟩
      left_inv := fun g ↦ by
        apply Subtype.ext; apply Equiv.ext; intro x
        by_cases hx : x ∈ S
        · have hxC : x ∉ Sᶜ := by simpa using hx
          change Perm.ofSubtype _ (Perm.ofSubtype _ x) = g.1 x
          rw [Perm.ofSubtype_apply_of_not_mem _ hxC, Perm.ofSubtype_apply_of_mem _ hx]; rfl
        · have hxC : x ∈ Sᶜ := Finset.mem_compl.mpr hx
          change Perm.ofSubtype _ (Perm.ofSubtype _ x) = g.1 x
          rw [Perm.ofSubtype_apply_of_mem _ hxC]
          have hgx_nS : g.1 x ∉ S := fun h ↦ hx ((g.2 x).mpr h)
          exact Perm.ofSubtype_apply_of_not_mem _ hgx_nS
      right_inv := fun ⟨σ, τ⟩ ↦ by
        apply Prod.ext
        · apply Equiv.ext; intro x
          apply Subtype.ext
          change Perm.ofSubtype σ (Perm.ofSubtype τ x.1) = (σ x).1
          have hxC : x.1 ∉ Sᶜ := by simp
          rw [Perm.ofSubtype_apply_of_not_mem τ hxC, Perm.ofSubtype_apply_of_mem σ x.2]
        · apply Equiv.ext; intro x
          apply Subtype.ext
          change Perm.ofSubtype σ (Perm.ofSubtype τ x.1) = (τ x).1
          rw [Perm.ofSubtype_apply_of_mem τ x.2]
          exact Perm.ofSubtype_apply_of_not_mem σ (Finset.mem_compl.mp (τ x).2) }
  have hcard_stab : Nat.card (finsetStab S) = S.card.factorial * Sᶜ.card.factorial := by
    rw [Nat.card_congr eqv, Nat.card_prod, Nat.card_perm, Nat.card_perm,
      Nat.card_eq_fintype_card (α := S), Fintype.card_coe,
      Nat.card_eq_fintype_card (α := ↥(Sᶜ)), Fintype.card_coe]
  have hleA :
      Nat.card (finsetStab S) ≤ 2 * Nat.card ↥(finsetStab S ⊓ alternatingGroup (Fin n)) := by
    rcases card_inf_alternating_eq_or_two_mul (finsetStab S) with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
  have hinf_le : finsetStab S ⊓ alternatingGroup (Fin n) ≤ G ⊓ finsetStab S := fun g hg ↦
    ⟨hAG hg.2, hg.1⟩
  have hcard_le : Nat.card ↥(finsetStab S ⊓ alternatingGroup (Fin n)) ≤
      Nat.card ↥(G ⊓ finsetStab S) :=
    Nat.le_of_dvd Nat.card_pos (Subgroup.card_dvd_of_le hinf_le)
  omega

/-- Key Dedekind-kernel bound for `n = 12, 13`: if `K ≤ Perm (Fin n)` (`8 ≤ n`) is primitive
without `A_n`, stabilizes `S` of size `5` on `K_S := K ⊓ finsetStab S`, and `K_S` stabilizes a
disjoint subset `Ω` with `5 ≤ |Ω|`, `|(S ∪ Ω)ᶜ| ≤ 3`, and `A_Ω ≤ K_S|_Ω`, then `|K_S| ∣ 120`. -/
theorem card_finsetStab_dvd_120_of_alt_suborbit {n : ℕ} (hn : 8 ≤ n)
    {K : Subgroup (Perm (Fin n))} (hKprim : MulAction.IsPreprimitive K (Fin n))
    (hnoK : ¬ alternatingGroup (Fin n) ≤ K)
    {S Ω : Finset (Fin n)} (hS5 : S.card = 5)
    (hΩ5 : 5 ≤ Ω.card) (hRc3 : (S ∪ Ω)ᶜ.card ≤ 3)
    (hKS_stabΩ : ∀ g ∈ K ⊓ finsetStab S, ∀ x : Fin n, x ∈ Ω ↔ g x ∈ Ω)
    (hAΩ : alternatingGroup Ω ≤ (restrictStabHom Ω (K ⊓ finsetStab S) hKS_stabΩ).range) :
    Nat.card ↥(K ⊓ finsetStab S) ∣ 120 := by
  classical
  let KS : Subgroup (Perm (Fin n)) := K ⊓ finsetStab S
  let φS := restrictStabHom S KS (fun _ hg ↦ hg.2)
  let N : Subgroup KS := φS.ker
  let φΩ := restrictStabHom Ω KS hKS_stabΩ
  have hN_norm_alt : ∀ a ∈ alternatingGroup Ω, ∀ y ∈ N.map φΩ, a * y * a⁻¹ ∈ N.map φΩ := by
    rintro a ha _ ⟨g, hgN, rfl⟩
    obtain ⟨k, rfl⟩ := hAΩ ha
    refine ⟨k * g * k⁻¹, (MonoidHom.normal_ker φS).conj_mem g hgN k, by
      simp [φΩ, KS, map_mul, map_inv]⟩
  let M : Subgroup (alternatingGroup Ω) := (N.map φΩ).subgroupOf (alternatingGroup Ω)
  have hM_norm : M.Normal := by
    constructor
    intro m hm a
    change (a * m * a⁻¹ : alternatingGroup Ω).1 ∈ N.map φΩ
    exact hN_norm_alt a.1 a.2 m.1 hm
  have hsimple : IsSimpleGroup (alternatingGroup Ω) :=
    alternatingGroup.isSimpleGroup (by rw [Nat.card_eq_fintype_card, Fintype.card_coe]; exact hΩ5)
  rcases hsimple.eq_bot_or_eq_top_of_normal M with hMbot | hMtop
  · -- `M = ⊥` forces `N.map φΩ = ⊥`, then `N = ⊥`, so `φS` is injective and `|KS| ∣ 5! = 120`
    have hinf_bot : ∀ y ∈ N.map φΩ, y ∈ alternatingGroup Ω → y = 1 := fun y hy hyA ↦ by
      have hm : (⟨y, hyA⟩ : alternatingGroup Ω) ∈ M := hy
      rw [hMbot, Subgroup.mem_bot] at hm
      exact congrArg Subtype.val hm
    have hNΩ_bot : ∀ y ∈ N.map φΩ, y = 1 := fun y hy ↦ by
      by_contra hy1
      have hex : ∃ u : Ω, y u ≠ u := by
        by_contra hall; push Not at hall; exact hy1 (Equiv.ext hall)
      obtain ⟨u, hu⟩ := hex
      let rem : Finset Ω := Finset.univ \ {u, y u}
      have hrem_ge : 2 ≤ rem.card := by
        have h1 : ({u, y u} : Finset Ω).card = 2 := Finset.card_pair hu.symm
        have h2 : ({u, y u} : Finset Ω) ⊆ Finset.univ := Finset.subset_univ _
        have h3 : rem.card = Fintype.card Ω - 2 := by
          rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, h1]
        rw [Fintype.card_coe] at h3; omega
      obtain ⟨v, hv_rem⟩ := Finset.card_pos.mp (by omega : 0 < rem.card)
      obtain ⟨w, hw_rem, hwv⟩ :=
        Finset.exists_mem_ne (by omega : 1 < rem.card) v
      have hv_ne_u : v ≠ u := fun h ↦ by simp [rem, h] at hv_rem
      have hv_ne_yu : v ≠ y u := fun h ↦ by simp [rem, h] at hv_rem
      have hw_ne_u : w ≠ u := fun h ↦ by simp [rem, h] at hw_rem
      have hw_ne_yu : w ≠ y u := fun h ↦ by simp [rem, h] at hw_rem
      let a : Perm Ω := Equiv.swap u v * Equiv.swap v w
      have haA : a ∈ alternatingGroup Ω := by
        rw [mem_alternatingGroup]
        simp [a, Perm.sign_swap hv_ne_u.symm, Perm.sign_swap hwv.symm]
      let c : Perm Ω := (a * y * a⁻¹) * y⁻¹
      have hcN : c ∈ N.map φΩ := (N.map φΩ).mul_mem (hN_norm_alt a haA y hy) ((N.map φΩ).inv_mem hy)
      have hcA : c ∈ alternatingGroup Ω := by
        rw [mem_alternatingGroup] at haA ⊢
        simp [c, map_mul, map_inv, haA]
      have hc1 : c = 1 := hinf_bot c hcN hcA
      have hcomm : a * y = y * a := by
        have : a * y * a⁻¹ = y := eq_of_mul_inv_eq_one hc1
        calc a * y = (a * y * a⁻¹) * a := by group
          _ = y * a := by rw [this]
      have hau : a u = v := by simp [a, Equiv.swap_apply_of_ne_of_ne, hv_ne_u.symm, hw_ne_u.symm]
      have hayu : a (y u) = y u := by
        simp [a, Equiv.swap_apply_of_ne_of_ne, hv_ne_yu.symm, hw_ne_yu.symm, hu]
      have heq : y u = y v := by
        calc y u = a (y u) := hayu.symm
          _ = (a * y) u := rfl
          _ = (y * a) u := congrArg (fun p : Perm Ω ↦ p u) hcomm
          _ = y (a u) := rfl
          _ = y v := by rw [hau]
      exact hv_ne_u (y.injective heq).symm
    have hker_bot : ∀ g ∈ N, g = 1 := fun g hgN ↦ by
      have hgΩ : φΩ g = 1 := hNΩ_bot (φΩ g) ⟨g, hgN, rfl⟩
      have hfixS : ∀ x ∈ S, g.1 x = x := fun x hx ↦
        congrArg Subtype.val (Equiv.Perm.congr_fun (MonoidHom.mem_ker.mp hgN) ⟨x, hx⟩)
      have hfixΩ : ∀ x ∈ Ω, g.1 x = x := fun x hx ↦
        congrArg Subtype.val (Equiv.Perm.congr_fun hgΩ ⟨x, hx⟩)
      by_contra hg1
      have hg1' : g.1 ≠ 1 := fun h ↦ hg1 (Subtype.ext h)
      have hsupp_sub : g.1.support ⊆ (S ∪ Ω)ᶜ := fun x hx ↦ by
        rw [Finset.mem_compl, Finset.mem_union]
        rintro (hxS | hxΩ)
        · exact Perm.mem_support.mp hx (hfixS x hxS)
        · exact Perm.mem_support.mp hx (hfixΩ x hxΩ)
      have hsupp_le3 : g.1.support.card ≤ 3 :=
        (Finset.card_le_card hsupp_sub).trans hRc3
      obtain ⟨hcyc, hc2 | hc3⟩ := isCycle_of_card_support_eq_two_or_three hg1' hsupp_le3
      · exact hnoK (TauCeti.alternatingGroup_le_of_isPreprimitive_of_isCycle_mem hKprim
          Nat.prime_two (by rw [Nat.card_eq_fintype_card, Fintype.card_fin]; omega)
          hcyc hc2 g.2.1)
      · exact hnoK (TauCeti.alternatingGroup_le_of_isPreprimitive_of_isCycle_mem hKprim
          (by decide : Nat.Prime 3) (by rw [Nat.card_eq_fintype_card, Fintype.card_fin]; omega)
          hcyc hc3 g.2.1)
    have hφS_inj : Function.Injective φS := (MonoidHom.ker_eq_bot_iff φS).mp (by
      rw [Subgroup.eq_bot_iff_forall]; exact hker_bot)
    have hd := Subgroup.card_dvd_of_injective φS hφS_inj
    rw [Nat.card_perm, Nat.card_eq_fintype_card (α := S), Fintype.card_coe, hS5,
      show (5 : ℕ).factorial = 120 by decide] at hd
    exact hd
  · -- `M = ⊤`: lift a `5`-cycle on `Ω` to `g ∈ N`; then `g ^ 6 ∈ K` is a `5`-cycle on `Fin n`!
    exfalso
    obtain ⟨σ, hσA, hσcyc, hσcard5⟩ :=
      exists_five_cycle_mem_alternatingGroup (α := Ω) (by rw [Fintype.card_coe]; exact hΩ5)
    have hσ_mem : σ ∈ N.map φΩ := by
      have hm : (⟨σ, hσA⟩ : alternatingGroup Ω) ∈ M := by rw [hMtop]; trivial
      exact hm
    obtain ⟨g, hgN, hφΩg⟩ := hσ_mem
    let R : Finset (Fin n) := (S ∪ Ω)ᶜ
    have hKS_stabR : ∀ h ∈ KS, ∀ x : Fin n, x ∈ R ↔ h x ∈ R := fun h hh x ↦ by
      simp only [R, Finset.mem_compl, Finset.mem_union]
      exact not_congr (or_congr (hh.2 x) (hKS_stabΩ h hh x))
    let φR := restrictStabHom R KS hKS_stabR
    have hordR_dvd6 : Nat.card (Perm R) ∣ 6 := by
      rw [Nat.card_perm, Nat.card_eq_fintype_card (α := R), Fintype.card_coe]
      have hR3 : R.card ≤ 3 := hRc3
      interval_cases h : R.card <;> decide
    have hφRg6 : (φR g) ^ 6 = 1 := by
      obtain ⟨c, hc⟩ := hordR_dvd6
      rw [hc, pow_mul, Nat.card_eq_fintype_card, pow_card_eq_one, one_pow]
    have hσ5 : σ ^ 5 = 1 := by
      rw [← hσcard5, ← hσcyc.orderOf]
      exact pow_orderOf_eq_one σ
    have hσ6 : σ ^ 6 = σ := by
      rw [show (6 : ℕ) = 5 + 1 by rfl, pow_succ, hσ5, one_mul]
    have hpow_eq : ∀ (k : ℕ) (x : Fin n),
        (x ∈ S → (g.1 ^ k) x = x) ∧
        (∀ hxΩ : x ∈ Ω, (g.1 ^ k) x = ((σ ^ k) ⟨x, hxΩ⟩).1) ∧
        (∀ hxR : x ∈ R, (g.1 ^ k) x = (((φR g) ^ k) ⟨x, hxR⟩).1) := fun k ↦ by
      induction k with
      | zero => intro x; exact ⟨fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl⟩
      | succ k ih =>
        intro x
        refine ⟨fun hxS ↦ ?_, fun hxΩ ↦ ?_, fun hxR ↦ ?_⟩
        · rw [pow_succ', Perm.coe_mul, Function.comp_apply, (ih x).1 hxS]
          exact congrArg Subtype.val (Equiv.Perm.congr_fun (MonoidHom.mem_ker.mp hgN) ⟨x, hxS⟩)
        · rw [pow_succ', Perm.coe_mul, Function.comp_apply, (ih x).2.1 hxΩ]
          have h1 : g.1 ((σ ^ k) ⟨x, hxΩ⟩).1 = (φΩ g ((σ ^ k) ⟨x, hxΩ⟩)).1 := rfl
          rw [h1, hφΩg]; simp [pow_succ']
        · rw [pow_succ', Perm.coe_mul, Function.comp_apply, (ih x).2.2 hxR]
          have h1 : g.1 (((φR g) ^ k) ⟨x, hxR⟩).1 = (φR g (((φR g) ^ k) ⟨x, hxR⟩)).1 := rfl
          rw [h1]; simp [pow_succ']
    have hg6_eq : g.1 ^ 6 = Perm.ofSubtype σ := by
      apply Equiv.ext; intro x
      by_cases hxΩ : x ∈ Ω
      · rw [(hpow_eq 6 x).2.1 hxΩ, hσ6, Perm.ofSubtype_apply_of_mem σ hxΩ]
      · rw [Perm.ofSubtype_apply_of_not_mem σ hxΩ]
        by_cases hxS : x ∈ S
        · exact (hpow_eq 6 x).1 hxS
        · have hxR : x ∈ R := Finset.mem_compl.mpr (by simp [hxS, hxΩ])
          rw [(hpow_eq 6 x).2.2 hxR, hφRg6]; rfl
    have hg6K : g.1 ^ 6 ∈ K := K.pow_mem g.2.1 6
    obtain ⟨hcyc', hcard'⟩ := isCycle_ofSubtype_and_card hσcyc hσcard5
    rw [← hg6_eq] at hcyc' hcard'
    exact hnoK (TauCeti.alternatingGroup_le_of_isPreprimitive_of_isCycle_mem hKprim
      (by decide : Nat.Prime 5) (by rw [Nat.card_eq_fintype_card, Fintype.card_fin]; omega)
      hcyc' hcard' hg6K)

/-- Lift a subset `T : Finset (Fin m)` stabilized by the transported restriction `K'` of
`K ⊓ finsetStab S` along `e : ↥(Sᶜ) ≃ Fin m` (with `A_T ≤ K'|_T`) back to a disjoint subset
`Ω : Finset (Fin n)` with `A_Ω ≤ (K ⊓ finsetStab S)|_Ω`. -/
theorem lift_alt_suborbit_from_equiv {n m : ℕ}
    {K : Subgroup (Perm (Fin n))} {S : Finset (Fin n)} (e : ↥(Sᶜ) ≃ Fin m)
    {T : Finset (Fin m)}
    (hK'stabT : ∀ g ∈ ((restrictStabHom Sᶜ (K ⊓ finsetStab S)
        (fun _ hg x ↦ by simp [hg.2 x])).range.map (permCongrMulEquivMid e).toMonoidHom),
      ∀ i : Fin m, i ∈ T ↔ g i ∈ T)
    (hAT : alternatingGroup T ≤
      (restrictStabHom T ((restrictStabHom Sᶜ (K ⊓ finsetStab S)
        (fun _ hg x ↦ by simp [hg.2 x])).range.map (permCongrMulEquivMid e).toMonoidHom)
        hK'stabT).range) :
    ∃ (Ω : Finset (Fin n)) (hKS_stabΩ : ∀ g ∈ K ⊓ finsetStab S, ∀ x : Fin n, x ∈ Ω ↔ g x ∈ Ω),
      _root_.Disjoint S Ω ∧ Ω.card = T.card ∧
      alternatingGroup Ω ≤ (restrictStabHom Ω (K ⊓ finsetStab S) hKS_stabΩ).range := by
  classical
  let KS : Subgroup (Perm (Fin n)) := K ⊓ finsetStab S
  let φC := restrictStabHom Sᶜ KS (fun _ hg x ↦ by simp [hg.2 x])
  let ψ : Perm ↥(Sᶜ) ≃* Perm (Fin m) := permCongrMulEquivMid e
  let K' : Subgroup (Perm (Fin m)) := φC.range.map ψ.toMonoidHom
  let f : Fin m → Fin n := fun i ↦ (e.symm i).1
  have hf_inj : Function.Injective f := fun i j h ↦ e.symm.injective (Subtype.ext h)
  let Ω : Finset (Fin n) := T.image f
  have hΩ_sub_Sc : ∀ x ∈ Ω, x ∈ Sᶜ := fun x hx ↦ by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    exact (e.symm i).2
  have hdisj : _root_.Disjoint S Ω :=
    Finset.disjoint_left.mpr fun x hxS hxΩ ↦ Finset.mem_compl.mp (hΩ_sub_Sc x hxΩ) hxS
  have hΩ_card : Ω.card = T.card := Finset.card_image_of_injective T hf_inj
  have hKS_stabΩ : ∀ g ∈ KS, ∀ x : Fin n, x ∈ Ω ↔ g x ∈ Ω := fun g hg x ↦ by
    by_cases hxSc : x ∈ Sᶜ
    · have hgxSc : g x ∈ Sᶜ := by
        simp only [Finset.mem_compl] at hxSc ⊢
        exact fun h ↦ hxSc ((hg.2 x).mpr h)
      have hmemK' : ψ (φC ⟨g, hg⟩) ∈ K' := ⟨φC ⟨g, hg⟩, ⟨⟨g, hg⟩, rfl⟩, rfl⟩
      have hiff := hK'stabT (ψ (φC ⟨g, hg⟩)) hmemK' (e ⟨x, hxSc⟩)
      have h1 : x ∈ Ω ↔ e ⟨x, hxSc⟩ ∈ T := by
        simp only [Ω, Finset.mem_image]
        exact ⟨fun ⟨i, hiT, hi⟩ ↦ by
          have : i = e ⟨x, hxSc⟩ := e.symm.injective (Subtype.ext (hi.trans (by simp)))
          rwa [← this],
          fun h ↦ ⟨e ⟨x, hxSc⟩, h, by simp [f]⟩⟩
      have h2 : g x ∈ Ω ↔ (ψ (φC ⟨g, hg⟩)) (e ⟨x, hxSc⟩) ∈ T := by
        have happ : (ψ (φC ⟨g, hg⟩)) (e ⟨x, hxSc⟩) = e ⟨g x, hgxSc⟩ := by
          change e (φC ⟨g, hg⟩ (e.symm (e ⟨x, hxSc⟩))) = e ⟨g x, hgxSc⟩
          rw [e.symm_apply_apply]; rfl
        rw [happ]
        simp only [Ω, Finset.mem_image]
        exact ⟨fun ⟨i, hiT, hi⟩ ↦ by
          have : i = e ⟨g x, hgxSc⟩ := e.symm.injective (Subtype.ext (hi.trans (by simp)))
          rwa [← this],
          fun h ↦ ⟨e ⟨g x, hgxSc⟩, h, by simp [f]⟩⟩
      exact h1.trans (hiff.trans h2.symm)
    · have hgxSc : g x ∉ Sᶜ := fun h ↦ hxSc (by
        simp only [Finset.mem_compl] at h ⊢; exact fun hxS ↦ h ((hg.2 x).mp hxS))
      exact ⟨fun h ↦ (hxSc (hΩ_sub_Sc x h)).elim, fun h ↦ (hgxSc (hΩ_sub_Sc (g x) h)).elim⟩
  let eT : T ≃ Ω :=
    { toFun := fun i ↦ ⟨f i.1, Finset.mem_image.mpr ⟨i.1, i.2, rfl⟩⟩
      invFun := fun x ↦ ⟨e ⟨x.1, hΩ_sub_Sc x.1 x.2⟩, by
        obtain ⟨i, hiT, hi⟩ := Finset.mem_image.mp x.2
        have : e ⟨x.1, hΩ_sub_Sc x.1 x.2⟩ = i := by
          apply e.symm.injective; apply Subtype.ext
          rw [e.symm_apply_apply]; exact hi.symm
        rwa [this]⟩
      left_inv := fun i ↦ Subtype.ext (by
        change e ⟨(e.symm i.1).1, _⟩ = i.1
        exact e.apply_symm_apply i.1)
      right_inv := fun x ↦ Subtype.ext (by
        change (e.symm (e ⟨x.1, hΩ_sub_Sc x.1 x.2⟩)).1 = x.1
        rw [e.symm_apply_apply]) }
  refine ⟨Ω, hKS_stabΩ, hdisj, hΩ_card, fun σ hσA ↦ ?_⟩
  let τ : Perm T := Equiv.permCongr eT.symm σ
  have hτA : τ ∈ alternatingGroup T := by
    rw [mem_alternatingGroup] at hσA ⊢
    rwa [Perm.sign_permCongr]
  obtain ⟨⟨k', hk'⟩, hk'τ⟩ := hAT hτA
  obtain ⟨_, ⟨k, rfl⟩, rfl⟩ := hk'
  refine ⟨k, ?_⟩
  apply Equiv.ext; intro x; apply Subtype.ext
  have h1 : (τ (eT.symm x)).1 =
      e ⟨k.1 x.1, hΩ_sub_Sc (k.1 x.1) ((hKS_stabΩ k.1 k.2 x.1).mp x.2)⟩ := by
    have h2 := congrArg (fun p : Perm T ↦ (p (eT.symm x)).1) hk'τ
    refine h2.symm.trans ?_
    change e (φC k (e.symm (e ⟨x.1, hΩ_sub_Sc x.1 x.2⟩))) = _
    rw [e.symm_apply_apply]; rfl
  have h3 : (eT (τ (eT.symm x))).1 = (σ x).1 := by
    change (eT (eT.symm (σ (eT (eT.symm x))))).1 = (σ x).1
    rw [eT.apply_symm_apply, eT.apply_symm_apply]
  rw [← h3]
  change k.1 x.1 = (e.symm (τ (eT.symm x)).1).1
  rw [h1, e.symm_apply_apply]

/-- Degree-11 case of the Liebeck–Praeger–Saxl alternating factorization theorem. -/
theorem lps_alternating_deg_eleven
    {G H K : Subgroup (Perm (Fin 11))} (hAG : alternatingGroup (Fin 11) ≤ G)
    (hHG : H ≤ G) (hKG : K ≤ G)
    (hFact : (H.subgroupOf G).IsFactorization (K.subgroupOf G))
    (hnoK : ¬ alternatingGroup (Fin 11) ≤ K)
    (hSolv : Group.IsSolvable H) :
    HasHomogeneousSubfactorPair 11 H K := by
  classical
  have h19958400 : 19958400 ∣ Nat.card H * Nat.card K := by
    have h := half_factorial_dvd_mul_card_of_factorization (by decide) hAG hHG hKG hFact
    simpa [Nat.factorial] using h
  have h7_or : 7 ∣ Nat.card H ∨ 7 ∣ Nat.card K :=
    prime_dvd_card_or_of_factorization (by decide) hAG hHG hKG hFact (by decide) (by decide)
  rcases h7_or with h7H | h7K
  · -- Case 1: `7 ∣ |H|` → `11 ∣ |K|` (`K` primitive) and `5 ∤ |H|`, so `25 ∣ |K|` → Jordan
    exfalso
    have hno11H : ¬ 11 ∣ Nat.card H := fun h11H ↦
      not_dvd_two_primes_gt_half_of_isSolvable hSolv (by decide : Nat.Prime 7)
        (by decide : Nat.Prime 11) (by decide) (by decide) (by decide) ⟨h7H, h11H⟩
    have h11K : 11 ∣ Nat.card K :=
      (prime_dvd_card_or_of_factorization (by decide) hAG hHG hKG hFact
        (by decide) (by decide)).resolve_left hno11H
    obtain ⟨σ11, hσ11K, hσ11cyc, hσ11card⟩ :=
      exists_isCycle_of_prime_dvd_card_gt_half (by decide : Nat.Prime 11) (by decide) h11K
    have hKtr : MulAction.IsPretransitive K (Fin 11) :=
      isPretransitive_of_isCycle_support_card_eq hσ11K hσ11cyc (by simpa using hσ11card)
    have hKprim : MulAction.IsPreprimitive K (Fin 11) :=
      isPreprimitive_of_prime_dvd_card_gt_half (by decide : Nat.Prime 11) (by decide) h11K
    obtain ⟨Δ, hΔstab, _, _, hcases⟩ :=
      solvable_orbit_of_prime_gt_half hSolv (by decide : Nat.Prime 7) (by decide) (by decide) h7H
    have hno5H : ¬ 5 ∣ Nat.card H := by
      rcases hcases with ⟨hΔ7, hran42⟩ | ⟨m, hm2, hΔ2m, h2m8, hran⟩
      · have hSc4 : Δᶜ.card = 4 := by rw [Finset.card_compl, Fintype.card_fin, hΔ7]
        have hH_dvd : Nat.card H ∣ 42 * 24 := by
          have hd := (card_dvd_card_restrict_mul_factorial_compl hΔstab).trans
            (Nat.mul_dvd_mul_right hran42 _)
          rw [hSc4] at hd; simpa [Nat.factorial] using hd
        exact fun h5 ↦ absurd (h5.trans hH_dvd) (by decide)
      · have hm3 : m = 3 := by
          have hle : m ≤ 3 := by
            by_contra h4
            have : 16 ≤ 2 ^ m := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 4 ≤ m)
            omega
          interval_cases m <;> omega
        subst hm3
        have hΔ8 : Δ.card = 8 := by simpa using hΔ2m
        have hSc3 : Δᶜ.card = 3 := by rw [Finset.card_compl, Fintype.card_fin, hΔ8]
        have hran1344 : Nat.card (restrictStabHom Δ H hΔstab).range ∣ 1344 := by
          simpa [Fin.prod_univ_three] using hran
        have hH_dvd : Nat.card H ∣ 1344 * 6 := by
          have hd := (card_dvd_card_restrict_mul_factorial_compl hΔstab).trans
            (Nat.mul_dvd_mul_right hran1344 _)
          rw [hSc3] at hd; simpa [Nat.factorial] using hd
        exact fun h5 ↦ absurd (h5.trans hH_dvd) (by decide)
    have h25K : 5 * 5 ∣ Nat.card K := by
      have hcop : Nat.Coprime (5 * 5) (Nat.card H) :=
        ((Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 5)).mpr hno5H).mul_left
          ((Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 5)).mpr hno5H)
      exact hcop.dvd_of_dvd_mul_left ((by decide : 5 * 5 ∣ 19958400).trans h19958400)
    exact hnoK (alternatingGroup_le_of_isPreprimitive_of_sq_prime_le_sub_three hKprim
      (by decide : Nat.Prime 5) (by decide) (by decide) (by decide) h25K)
  · -- Case 2: `7 ∣ |K|`
    by_cases hKtr : MulAction.IsPretransitive K (Fin 11)
    · exfalso
      have hKprim : MulAction.IsPreprimitive K (Fin 11) :=
        isPreprimitive_of_prime_dvd_card_gt_half (by decide : Nat.Prime 7) (by decide) h7K
      exact hnoK (alternatingGroup_le_of_isPreprimitive_of_prime_gt_half_le_sub_three hKprim
        (by decide : Nat.Prime 7) (by decide) (by decide) h7K)
    · obtain ⟨Δ, hΔstab, hΔ7, hΔprim, h7Δ⟩ :=
        exists_orbit_primitive_of_prime_dvd_card_gt_half (by decide : Nat.Prime 7) (by decide) h7K
      have hΔlt : Δ.card < 11 := by
        by_contra hge
        have heq : Δ = Finset.univ := Finset.eq_univ_of_card Δ (by
          have := Finset.card_le_univ Δ; rw [Fintype.card_fin] at this ⊢; omega)
        apply hKtr; constructor; intro x y
        obtain ⟨⟨_, g, rfl⟩, hg⟩ := hΔprim.toIsPretransitive.exists_smul_eq
          ⟨x, heq ▸ Finset.mem_univ x⟩ ⟨y, heq ▸ Finset.mem_univ y⟩
        exact ⟨g, congrArg Subtype.val hg⟩
      have hSc_eq : Δᶜ.card = 11 - Δ.card := by rw [Finset.card_compl, Fintype.card_fin]
      have hSc_pos : 1 ≤ Δᶜ.card := by omega
      have h2Sc : 2 * Δᶜ.card ≤ 11 := by omega
      have hHhom : ∀ s t : Finset (Fin 11), s.card = Δᶜ.card → t.card = Δᶜ.card →
          ∃ σ ∈ H, s.image σ = t :=
        isKHomogeneous_of_stabilizes_of_factorization (by decide) hAG hFact rfl fun σ hσ ↦
          image_eq_self_of_mem_finsetStab ((mem_finsetStab_iff Δᶜ σ).mpr
            (fun x ↦ by simp [hΔstab σ hσ x]))
      obtain ⟨hSc_le3, hSc2_imp, hSc3_imp⟩ :=
        k_le_of_isSolvable_isKHomogeneous hSolv (by rw [Fintype.card_fin]; exact h2Sc) hHhom
      have hSc_ne3 : Δᶜ.card ≠ 3 := fun h3 ↦ by
        obtain ⟨m, _, _, h11_2m⟩ := hSc3_imp h3
        rw [Fintype.card_fin] at h11_2m
        exact not_eq_two_pow_of_odd_prime_dvd (by decide : Nat.Prime 11) (by decide) (dvd_refl 11)
          ⟨m, h11_2m⟩
      clear hSc2_imp hSc3_imp
      have hΔ9_or_10 : Δ.card = 9 ∨ Δ.card = 10 := by omega
      rcases hΔ9_or_10 with hΔ9 | hΔ10
      · -- `Δ.card = 9`, `Δᶜ.card = 2`: `H` transitive solvable on 11 pts gives `81 ∣ |K|_Δ|`
        have hSc2 : Δᶜ.card = 2 := by rw [Finset.card_compl, Fintype.card_fin, hΔ9]
        have hHtr : MulAction.IsPretransitive H (Fin 11) :=
          isPretransitive_of_stabilizes_of_factorization (by decide) hAG hFact
            (by omega) hΔlt hΔstab
        have hH110 : Nat.card H ∣ 110 := by
          have h := card_dvd_prime_mul_pred_of_isPretransitive_of_isSolvable hHtr hSolv
            (by decide : Nat.Prime 11) (by simp)
          simpa using h
        have hno3H : ¬ 3 ∣ Nat.card H := fun h3 ↦ absurd (h3.trans hH110) (by decide)
        have h81K : 81 ∣ Nat.card K := by
          have hcop : Nat.Coprime 81 (Nat.card H) := by
            have h3 := (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 3)).mpr hno3H
            simpa [show (81 : ℕ) = 3 ^ 4 by decide] using h3.pow_left 4
          exact hcop.dvd_of_dvd_mul_left ((by decide : 81 ∣ 19958400).trans h19958400)
        have h81Δ : 81 ∣ Nat.card (restrictStabHom Δ K hΔstab).range := by
          have hd := h81K.trans (card_dvd_card_restrict_mul_factorial_compl hΔstab)
          rw [hSc2] at hd
          exact (show Nat.Coprime 81 2 by decide).dvd_of_dvd_mul_right
            (by simpa [Nat.factorial] using hd)
        have hAΔ : alternatingGroup Δ ≤ (restrictStabHom Δ K hΔstab).range := by
          by_contra hnoA
          have h1512 := card_dvd_1512_of_transitive_nine_seven (by rw [Fintype.card_coe, hΔ9])
            hΔprim.toIsPretransitive h7Δ hnoA
          exact absurd (h81Δ.trans h1512) (by decide)
        exact hasHomogeneousSubfactorPair_of_orbit_restrict_ge_right (by decide) hAG hFact
          hΔstab (by omega) (by omega) (by omega) (by omega) hAΔ
      · -- `Δ.card = 10`, `Δᶜ.card = 1`: Jordan (`7 + 3 = 10 ≤ Δ.card`)
        have hAΔ : alternatingGroup Δ ≤ (restrictStabHom Δ K hΔstab).range :=
          alternatingGroup_le_of_isPreprimitive_of_prime_gt_half_le_sub_three hΔprim
            (by decide : Nat.Prime 7) (by rw [Fintype.card_coe, hΔ10]; decide)
            (by rw [Fintype.card_coe, hΔ10]) h7Δ
        exact hasHomogeneousSubfactorPair_of_orbit_restrict_ge_right (by decide) hAG hFact
          hΔstab (by omega) (by omega) (by omega) (by omega) hAΔ

/-- Degree-12 case of the Liebeck–Praeger–Saxl alternating factorization theorem. -/
theorem lps_alternating_deg_twelve
    {G H K : Subgroup (Perm (Fin 12))} (hAG : alternatingGroup (Fin 12) ≤ G)
    (hHG : H ≤ G) (hKG : K ≤ G)
    (hFact : (H.subgroupOf G).IsFactorization (K.subgroupOf G))
    (hnoK : ¬ alternatingGroup (Fin 12) ≤ K)
    (hSolv : Group.IsSolvable H) :
    HasHomogeneousSubfactorPair 12 H K := by
  classical
  have h239500800 : 239500800 ∣ Nat.card H * Nat.card K := by
    have h := half_factorial_dvd_mul_card_of_factorization (by decide) hAG hHG hKG hFact
    simpa [Nat.factorial] using h
  have h7_or : 7 ∣ Nat.card H ∨ 7 ∣ Nat.card K :=
    prime_dvd_card_or_of_factorization (by decide) hAG hHG hKG hFact (by decide) (by decide)
  rcases h7_or with h7H | h7K
  · -- Case 1: `7 ∣ |H|` → `K` primitive; `5 ∤ |H|` killed by Jordan, `5 ∣ |H|` by Dedekind on 7 pts
    exfalso
    obtain ⟨Δ, hΔstab, hΔprim, h7HΔ, hcases⟩ :=
      solvable_orbit_of_prime_gt_half hSolv (by decide : Nat.Prime 7) (by decide) (by decide) h7H
    have hΔ7_or_8 : Δ.card = 7 ∨ Δ.card = 8 := by
      rcases hcases with ⟨h7, _⟩ | ⟨_, _, h2m, h8, _⟩
      · exact Or.inl h7
      · exact Or.inr (by omega)
    have hSc_ge2 : 2 ≤ Δᶜ.card := by rw [Finset.card_compl, Fintype.card_fin]; omega
    have h2Sc : 2 * Δᶜ.card ≤ 12 := by rw [Finset.card_compl, Fintype.card_fin]; omega
    have hKhom : ∀ s t : Finset (Fin 12), s.card = Δᶜ.card → t.card = Δᶜ.card →
        ∃ σ ∈ K, s.image σ = t :=
      isKHomogeneous_of_stabilizes_of_factorization (by decide) hAG
        (Subgroup.isFactorization_comm.mp hFact) rfl fun σ hσ ↦
          image_eq_self_of_mem_finsetStab ((mem_finsetStab_iff Δᶜ σ).mpr
            (fun x ↦ by simp [hΔstab σ hσ x]))
    have hKprim : MulAction.IsPreprimitive K (Fin 12) :=
      isPreprimitive_of_isTwoHomogeneous (by decide)
        (isKHomogeneous_of_le hSc_ge2 (by rw [Fintype.card_fin]; exact h2Sc) hKhom)
    by_cases h5H : 5 ∣ Nat.card H
    · -- `5 ∣ |H|` forces `Δ.card = 7`, `S := Δᶜ` (`|S| = 5`, `|Sᶜ| = 7`), `|H| ∣ 840`
      rcases hcases with ⟨hΔ7, hran42⟩ | ⟨m, hm2, hΔ2m, h2m8, hran⟩
      · let S : Finset (Fin 12) := Δᶜ
        have hS5 : S.card = 5 := by rw [Finset.card_compl, Fintype.card_fin, hΔ7]
        have hSc7 : Sᶜ.card = 7 := by rw [Finset.card_compl, Fintype.card_fin, hS5]
        have hHstabS : ∀ g ∈ H, ∀ x, x ∈ S ↔ g x ∈ S := fun g hg x ↦ by
          simp [S, hΔstab g hg x]
        have hHstabSc : ∀ g ∈ H, ∀ x, x ∈ Sᶜ ↔ g x ∈ Sᶜ := fun g hg x ↦ by
          simp [hHstabS g hg x]
        have hSc_eq : Sᶜ = Δ := compl_compl Δ
        have hHSc_eq : Nat.card (restrictStabHom Sᶜ H hHstabSc).range =
            Nat.card (restrictStabHom Δ H hΔstab).range := by
          have htr : ∀ (T : Finset (Fin 12)) (hT : T = Δ)
              (h1 : ∀ g ∈ H, ∀ x, x ∈ T ↔ g x ∈ T),
              Nat.card (restrictStabHom T H h1).range =
                Nat.card (restrictStabHom Δ H hΔstab).range := by
            rintro _ rfl _; rfl
          exact htr Sᶜ hSc_eq hHstabSc
        have hHSc42 : Nat.card (restrictStabHom Sᶜ H hHstabSc).range ∣ 42 :=
          hHSc_eq ▸ hran42
        have h7HSc : 7 ∣ Nat.card (restrictStabHom Sᶜ H hHstabSc).range :=
          hHSc_eq ▸ h7HΔ
        have h5HS : 5 ∣ Nat.card (restrictStabHom S H hHstabS).range := by
          have hd := h5H.trans (card_dvd_card_restrict_mul_compl hHstabS)
          have hcop : Nat.Coprime 5 (Nat.card (restrictStabHom Sᶜ H hHstabSc).range) :=
            (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 5)).mpr fun h5 ↦
              absurd (h5.trans hHSc42) (by decide)
          exact hcop.dvd_of_dvd_mul_right hd
        have hHS20 : Nat.card (restrictStabHom S H hHstabS).range ∣ 20 := by
          obtain ⟨σ5, hσ5, hσ5cyc, hσ5card⟩ := exists_isCycle_of_prime_dvd_card_gt_half
            (by decide : Nat.Prime 5) (by rw [Fintype.card_coe, hS5]; decide) h5HS
          have htrS : MulAction.IsPretransitive (restrictStabHom S H hHstabS).range S :=
            isPretransitive_of_isCycle_support_card_eq hσ5 hσ5cyc
              (by rw [Fintype.card_coe, hS5]; exact hσ5card)
          have hSolvS : Group.IsSolvable (restrictStabHom S H hHstabS).range :=
            Group.isSolvable_of_surjective (restrictStabHom S H hHstabS).rangeRestrict_surjective
          simpa using card_dvd_prime_mul_pred_of_isPretransitive_of_isSolvable htrS hSolvS
            (by decide : Nat.Prime 5) (by rw [Fintype.card_coe, hS5])
        have hH840 : Nat.card H ∣ 840 :=
          (card_dvd_card_restrict_mul_compl hHstabS).trans (Nat.mul_dvd_mul hHS20 hHSc42)
        -- Dedekind restriction to `Sᶜ` (`|Sᶜ| = 7`) and `lps_alternating_deg_seven`
        let GS : Subgroup (Perm (Fin 12)) := G ⊓ finsetStab S
        let KS : Subgroup (Perm (Fin 12)) := K ⊓ finsetStab S
        have hFactS : (H.subgroupOf GS).IsFactorization (KS.subgroupOf GS) :=
          dedekind_finsetStab_factorization hFact (fun g hg ↦ hHstabS g hg)
        let e : ↥(Sᶜ) ≃ Fin 7 := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hSc7])
        let ψ : Perm ↥(Sᶜ) ≃* Perm (Fin 7) := permCongrMulEquivMid e
        let φG := restrictStabHom Sᶜ GS (fun _ hg x ↦ by simp [hg.2 x])
        let φH := restrictStabHom Sᶜ H hHstabSc
        let φK := restrictStabHom Sᶜ KS (fun _ hg x ↦ by simp [hg.2 x])
        let G' : Subgroup (Perm (Fin 7)) := φG.range.map ψ.toMonoidHom
        let H' : Subgroup (Perm (Fin 7)) := φH.range.map ψ.toMonoidHom
        let K' : Subgroup (Perm (Fin 7)) := φK.range.map ψ.toMonoidHom
        have hA7_G' : alternatingGroup (Fin 7) ≤ G' := by
          intro τ hτ
          let σ : Perm ↥(Sᶜ) := ψ.symm τ
          have hσA : σ ∈ alternatingGroup ↥(Sᶜ) := by
            rw [mem_alternatingGroup] at hτ ⊢
            change Perm.sign (Equiv.permCongr e.symm τ) = 1
            rwa [Perm.sign_permCongr]
          have hGSc : G ⊓ finsetStab Sᶜ = GS := by
            ext g; simp only [GS, Subgroup.mem_inf, mem_finsetStab_iff, Finset.mem_compl]
            exact and_congr_right fun _ ↦ forall_congr' fun _ ↦ not_iff_not
          obtain ⟨⟨g, hgG, hgSc⟩, hgσ⟩ :=
            alternatingGroup_le_range_restrictStabHom_finsetStab hAG Sᶜ hσA
          have hgGS : g ∈ GS := hGSc ▸ ⟨hgG, hgSc⟩
          refine ⟨σ, ⟨⟨g, hgGS⟩, hgσ⟩, ?_⟩
          exact ψ.apply_symm_apply τ
        have hH'_le : H' ≤ G' := Subgroup.map_mono (by
          rintro _ ⟨h, rfl⟩; exact ⟨⟨h.1, hHG h.2, hHstabS h.1 h.2⟩, rfl⟩)
        have hK'_le : K' ≤ G' := Subgroup.map_mono (by
          rintro _ ⟨k, rfl⟩; exact ⟨⟨k.1, hKG k.2.1, k.2.2⟩, rfl⟩)
        have hFact' : (H'.subgroupOf G').IsFactorization (K'.subgroupOf G') := by
          rw [Subgroup.isFactorization_iff_exists_mul_eq]
          rintro ⟨_, _, ⟨g, rfl⟩, rfl⟩
          obtain ⟨h, hhH, k, hkKS, hmul⟩ := hFactS.exists_mul_eq g
          refine ⟨⟨ψ (φG h), ⟨φG h, ⟨h, rfl⟩, rfl⟩⟩, ⟨φH ⟨h.1, hhH⟩, ⟨⟨h.1, hhH⟩, rfl⟩, rfl⟩,
            ⟨ψ (φG k), ⟨φG k, ⟨k, rfl⟩, rfl⟩⟩, ⟨φK ⟨k.1, hkKS⟩, ⟨⟨k.1, hkKS⟩, rfl⟩, rfl⟩, ?_⟩
          apply Subtype.ext
          change ψ (φG h) * ψ (φG k) = ψ (φG g)
          rw [← map_mul, ← map_mul, hmul]
        have hH'_card : Nat.card H' = Nat.card φH.range :=
          Nat.card_congr
            (Subgroup.equivMapOfInjective φH.range ψ.toMonoidHom ψ.injective).symm.toEquiv
        have hH'42 : Nat.card H' ∣ 42 := hH'_card ▸ hHSc42
        have h7H' : 7 ∣ Nat.card H' := hH'_card ▸ h7HSc
        have hnoA7_H' : ¬ alternatingGroup (Fin 7) ≤ H' := fun hA ↦ by
          have hd := (Subgroup.card_dvd_of_le hA).trans hH'42
          rw [card_alternatingGroup_fin (by decide)] at hd
          exact absurd hd (by decide)
        have hnoA7_K' : ¬ alternatingGroup (Fin 7) ≤ K' := fun hA ↦ by
          have h7K' : 7 ∣ Nat.card K' := by
            have hd := Subgroup.card_dvd_of_le hA
            rw [card_alternatingGroup_fin (by decide)] at hd
            exact (by decide : 7 ∣ (7 : ℕ).factorial / 2).trans hd
          have hK'_eq : Nat.card K' = Nat.card φK.range :=
            Nat.card_congr (Subgroup.equivMapOfInjective φK.range ψ.toMonoidHom
              ψ.injective).symm.toEquiv
          have h7KS : 7 ∣ Nat.card KS :=
            (hK'_eq ▸ h7K').trans (Subgroup.card_range_dvd φK)
          have h7K : 7 ∣ Nat.card K := h7KS.trans (Subgroup.card_dvd_of_le inf_le_left)
          exact hnoK (alternatingGroup_le_of_isPreprimitive_of_prime_gt_half_le_sub_three hKprim
            (by decide : Nat.Prime 7) (by decide) (by decide) h7K)
        have hSolvH' : Group.IsSolvable H' := by
          have hSolvφH : Group.IsSolvable φH.range :=
            Group.isSolvable_of_surjective φH.rangeRestrict_surjective
          exact Group.isSolvable_of_surjective
            (f := (Subgroup.equivMapOfInjective φH.range ψ.toMonoidHom ψ.injective).toMonoidHom)
            (Subgroup.equivMapOfInjective φH.range ψ.toMonoidHom ψ.injective).surjective
        have h60K' : 60 ∣ Nat.card K' := by
          have h2520 : 2520 ∣ Nat.card H' * Nat.card K' := by
            have h := half_factorial_dvd_mul_card_of_factorization (by decide)
              hA7_G' hH'_le hK'_le hFact'
            simpa [Nat.factorial] using h
          obtain ⟨c, hc⟩ := hH'42
          have h1 : 2520 * c ∣ 42 * Nat.card K' := by
            obtain ⟨d, hd⟩ := h2520
            refine ⟨d, ?_⟩
            calc 42 * Nat.card K' = Nat.card H' * c * Nat.card K' := by rw [hc]
              _ = Nat.card H' * Nat.card K' * c := by ring
              _ = 2520 * d * c := by rw [hd]
              _ = 2520 * c * d := by ring
          obtain ⟨d, hd⟩ := h1
          exact ⟨c * d, by nlinarith⟩
        obtain ⟨k, π, hk1, hk5, hpair⟩ :=
          lps_alternating_deg_seven hA7_G' hH'_le hK'_le hFact' hnoA7_H' hnoA7_K' hSolvH'
        have hH'tr : MulAction.IsPretransitive H' (Fin 7) := by
          obtain ⟨σ7, hσ7, hσ7cyc, hσ7card⟩ :=
            exists_isCycle_of_prime_dvd_card_gt_half (by decide : Nat.Prime 7) (by decide) h7H'
          exact isPretransitive_of_isCycle_support_card_eq hσ7 hσ7cyc (by simpa using hσ7card)
        have hT_ex : ∃ (T : Finset (Fin 7))
            (hK'stabT : ∀ g ∈ K', ∀ i : Fin 7, i ∈ T ↔ g i ∈ T),
            5 ≤ T.card ∧ alternatingGroup T ≤ (restrictStabHom T K' hK'stabT).range := by
          rcases hpair with ⟨hH'hom, hK'fix, hK'stab⟩ | ⟨_, _, hH'stab⟩
          · let T₀ : Finset (Fin 7) := Finset.univ.filter fun i : Fin 7 ↦ (π i).val < k
            have hT₀_card : T₀.card = k := by
              have himg : T₀.image π = Finset.univ.filter fun j : Fin 7 ↦ j.val < k := by
                ext j
                simp only [T₀, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
                exact ⟨fun ⟨i, hi, hij⟩ ↦ hij ▸ hi, fun hj ↦ ⟨π⁻¹ j, by simpa using hj, by simp⟩⟩
              rw [← Finset.card_image_of_injective T₀ π.injective, himg]
              have hcard_lt : (Finset.univ.filter fun j : Fin 7 ↦ j.val < k).card = k := by
                let f : Fin k ↪ Fin 7 :=
                  ⟨fun i ↦ ⟨i.val, by omega⟩, fun _ _ h ↦ Fin.ext (congrArg (Fin.val (n := 7)) h)⟩
                have heq : (Finset.univ.filter fun j : Fin 7 ↦ j.val < k) = Finset.univ.map f := by
                  ext j
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, f]
                  exact ⟨fun hj ↦ ⟨⟨j.val, hj⟩, Fin.ext rfl⟩, fun ⟨i, hij⟩ ↦ hij ▸ i.2⟩
                rw [heq, Finset.card_map, Finset.card_univ, Fintype.card_fin]
              exact hcard_lt
            have hK'stabT₀ : ∀ g ∈ K', ∀ i : Fin 7, i ∈ T₀ ↔ g i ∈ T₀ := fun g hg i ↦ by
              simp only [T₀, Finset.mem_filter, Finset.mem_univ, true_and]
              have hmem : π * g * π⁻¹ ∈ K'.map (MulAut.conj π).toMonoidHom := ⟨g, hg, rfl⟩
              have hiff := hK'stab (π * g * π⁻¹) hmem (π i)
              simpa [Perm.mul_apply] using hiff
            have hch : Nat.choose 7 k ∣ 42 :=
              (choose_dvd_card_of_isKHomogeneous (by rw [Fintype.card_fin]; omega) hH'hom).trans
                hH'42
            have hcompl_lift : 5 ≤ T₀ᶜ.card →
                ∃ (T : Finset (Fin 7)) (hK'stabT : ∀ g ∈ K', ∀ i : Fin 7, i ∈ T ↔ g i ∈ T),
                  5 ≤ T.card ∧ alternatingGroup T ≤ (restrictStabHom T K' hK'stabT).range :=
              fun h5 ↦ by
                refine ⟨T₀ᶜ, fun g hg i ↦ by simp [hK'stabT₀ g hg i], h5, fun σ hσA ↦ ?_⟩
                let τ : Perm (Fin 7) := Perm.ofSubtype σ
                have hτA : τ ∈ alternatingGroup (Fin 7) := by
                  rw [mem_alternatingGroup] at hσA ⊢; simpa [τ] using hσA
                have hτK' : τ ∈ K' := by
                  have hconj : π * τ * π⁻¹ ∈ K'.map (MulAut.conj π).toMonoidHom := by
                    refine hK'fix (π * τ * π⁻¹) (by
                      rw [mem_alternatingGroup] at hτA ⊢; simp [map_mul, hτA]) fun i hi ↦ ?_
                    have hnot : π⁻¹ i ∉ T₀ᶜ := by
                      simp only [Finset.mem_compl, not_not, T₀, Finset.mem_filter,
                        Finset.mem_univ, true_and]
                      simpa using hi
                    change π (τ (π⁻¹ i)) = i
                    rw [Perm.ofSubtype_apply_of_not_mem σ hnot]; simp
                  obtain ⟨g, hgK', hg_eq⟩ := hconj
                  have : g = τ := mul_left_cancel (mul_right_cancel hg_eq)
                  exact this ▸ hgK'
                refine ⟨⟨τ, hτK'⟩, ?_⟩
                apply Equiv.ext; intro x; apply Subtype.ext
                exact Perm.ofSubtype_apply_of_mem σ x.2
            interval_cases k
            · exact hcompl_lift (by rw [Finset.card_compl, Fintype.card_fin, hT₀_card]; decide)
            · exact hcompl_lift (by rw [Finset.card_compl, Fintype.card_fin, hT₀_card])
            · exact absurd hch (by decide)
            · exact absurd hch (by decide)
            · -- `k = 5`, `T = T₀` (`|T| = 5`, `|Tᶜ| = 2`): `60 ∣ |K'|` gives `15 ∣ |K'|_T|`
              have hT₀c2 : T₀ᶜ.card = 2 := by rw [Finset.card_compl, Fintype.card_fin, hT₀_card]
              have h15 : 15 ∣ Nat.card (restrictStabHom T₀ K' hK'stabT₀).range := by
                have hd := h60K'.trans (card_dvd_card_restrict_mul_factorial_compl hK'stabT₀)
                rw [hT₀c2] at hd
                exact (show Nat.Coprime 15 2 by decide).dvd_of_dvd_mul_right
                  ((by decide : 15 ∣ 60).trans (by simpa [Nat.factorial] using hd))
              exact ⟨T₀, hK'stabT₀, by omega, alternatingGroup_le_of_fifteen_dvd_card_five
                (by rw [Fintype.card_coe, hT₀_card])
                ((by decide : 5 ∣ 15).trans h15) ((by decide : 3 ∣ 15).trans h15)⟩
          · -- `Or.inr` impossible since `H'` is transitive on `Fin 7`
            exfalso
            have h0lt : (0 : Fin 7).val < k := by simp; omega
            have h6ge : ¬ ((6 : Fin 7).val < k) := by simp; omega
            obtain ⟨⟨h, hhH'⟩, hh06⟩ := hH'tr.exists_smul_eq (π⁻¹ 0) (π⁻¹ 6)
            have hmem : π * h * π⁻¹ ∈ H'.map (MulAut.conj π).toMonoidHom := ⟨h, hhH', rfl⟩
            have hiff := hH'stab (π * h * π⁻¹) hmem 0
            have happ : (π * h * π⁻¹) 0 = 6 := by
              change π (h (π⁻¹ 0)) = 6
              have : h (π⁻¹ 0) = π⁻¹ 6 := hh06
              rw [this]; simp
            rw [happ] at hiff
            exact h6ge (hiff.mp h0lt)
        obtain ⟨T, hK'stabT, hT5, hAT⟩ := hT_ex
        obtain ⟨Ω, hKS_stabΩ, hdisj, hΩcard, hAΩ⟩ := lift_alt_suborbit_from_equiv e hK'stabT hAT
        have hRc3 : (S ∪ Ω)ᶜ.card ≤ 3 := by
          rw [Finset.card_compl, Fintype.card_fin, Finset.card_union_of_disjoint hdisj, hS5, hΩcard]
          omega
        have hKS120 : Nat.card KS ∣ 120 :=
          card_finsetStab_dvd_120_of_alt_suborbit (by decide) hKprim hnoK hS5
            (by omega) hRc3 hKS_stabΩ hAΩ
        have hlow : (5 : ℕ).factorial * (7 : ℕ).factorial ≤ 2 * Nat.card GS := by
          have h := two_mul_card_inf_finsetStab_ge hAG S
          rwa [hS5, hSc7] at h
        have hGS_le : Nat.card GS ≤ Nat.card H * Nat.card KS :=
          Nat.le_of_dvd (Nat.mul_pos Nat.card_pos Nat.card_pos)
            (card_dvd_mul_card_of_factorization (fun g hg ↦ ⟨hHG hg, hHstabS g hg⟩)
              (fun g hg ↦ ⟨hKG hg.1, hg.2⟩) hFactS)
        have hH_le : Nat.card H ≤ 840 := Nat.le_of_dvd (by decide) hH840
        have hKS_le : Nat.card KS ≤ 120 := Nat.le_of_dvd (by decide) hKS120
        have hfac : (5 : ℕ).factorial * (7 : ℕ).factorial = 604800 := by decide
        nlinarith
      · -- `Δ.card = 8` contradicts `5 ∣ |H|`
        have hm3 : m = 3 := by
          have hle : m ≤ 3 := by
            by_contra h4
            have : 16 ≤ 2 ^ m := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 4 ≤ m)
            omega
          interval_cases m <;> omega
        subst hm3
        have hΔ8 : Δ.card = 8 := by simpa using hΔ2m
        have hSc4 : Δᶜ.card = 4 := by rw [Finset.card_compl, Fintype.card_fin, hΔ8]
        have hran1344 : Nat.card (restrictStabHom Δ H hΔstab).range ∣ 1344 := by
          simpa [Fin.prod_univ_three] using hran
        have hH_dvd : Nat.card H ∣ 1344 * 24 := by
          have hd := (card_dvd_card_restrict_mul_factorial_compl hΔstab).trans
            (Nat.mul_dvd_mul_right hran1344 _)
          rw [hSc4] at hd; simpa [Nat.factorial] using hd
        exact absurd (h5H.trans hH_dvd) (by decide)
    · -- `¬ 5 ∣ |H|` → `25 ∣ |K|` → Jordan
      have h25K : 5 * 5 ∣ Nat.card K := by
        have hcop : Nat.Coprime (5 * 5) (Nat.card H) :=
          ((Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 5)).mpr h5H).mul_left
            ((Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 5)).mpr h5H)
        exact hcop.dvd_of_dvd_mul_left ((by decide : 5 * 5 ∣ 239500800).trans h239500800)
      exact hnoK (alternatingGroup_le_of_isPreprimitive_of_sq_prime_le_sub_three hKprim
        (by decide : Nat.Prime 5) (by decide) (by decide) (by decide) h25K)
  · -- Case 2: `7 ∣ |K|`
    by_cases hKtr : MulAction.IsPretransitive K (Fin 12)
    · exfalso
      have hKprim : MulAction.IsPreprimitive K (Fin 12) :=
        isPreprimitive_of_prime_dvd_card_gt_half (by decide : Nat.Prime 7) (by decide) h7K
      exact hnoK (alternatingGroup_le_of_isPreprimitive_of_prime_gt_half_le_sub_three hKprim
        (by decide : Nat.Prime 7) (by decide) (by decide) h7K)
    · obtain ⟨Δ, hΔstab, hΔ7, hΔprim, h7Δ⟩ :=
        exists_orbit_primitive_of_prime_dvd_card_gt_half (by decide : Nat.Prime 7) (by decide) h7K
      have hΔlt : Δ.card < 12 := by
        by_contra hge
        have heq : Δ = Finset.univ := Finset.eq_univ_of_card Δ (by
          have := Finset.card_le_univ Δ; rw [Fintype.card_fin] at this ⊢; omega)
        apply hKtr; constructor; intro x y
        obtain ⟨⟨_, g, rfl⟩, hg⟩ := hΔprim.toIsPretransitive.exists_smul_eq
          ⟨x, heq ▸ Finset.mem_univ x⟩ ⟨y, heq ▸ Finset.mem_univ y⟩
        exact ⟨g, congrArg Subtype.val hg⟩
      have hSc_pos : 1 ≤ Δᶜ.card := by rw [Finset.card_compl, Fintype.card_fin]; omega
      have h2Sc : 2 * Δᶜ.card ≤ 12 := by rw [Finset.card_compl, Fintype.card_fin]; omega
      have hHhom : ∀ s t : Finset (Fin 12), s.card = Δᶜ.card → t.card = Δᶜ.card →
          ∃ σ ∈ H, s.image σ = t :=
        isKHomogeneous_of_stabilizes_of_factorization (by decide) hAG hFact rfl fun σ hσ ↦
          image_eq_self_of_mem_finsetStab ((mem_finsetStab_iff Δᶜ σ).mpr
            (fun x ↦ by simp [hΔstab σ hσ x]))
      obtain ⟨_, hSc2_imp, _⟩ :=
        k_le_of_isSolvable_isKHomogeneous hSolv (by rw [Fintype.card_fin]; exact h2Sc) hHhom
      have hSc1 : Δᶜ.card = 1 := by
        by_contra hne
        obtain ⟨q, m, hq, hm, h12_qm⟩ := hSc2_imp (by omega)
        rw [Fintype.card_fin] at h12_qm
        exact not_prime_pow_of_two_primes Nat.prime_two (by decide : Nat.Prime 3) (by decide)
          (by decide) (by decide) ⟨q, m, hq, hm, h12_qm⟩
      have hΔ11 : Δ.card = 11 := by rw [Finset.card_compl, Fintype.card_fin] at hSc1; omega
      have hAΔ : alternatingGroup Δ ≤ (restrictStabHom Δ K hΔstab).range :=
        alternatingGroup_le_of_isPreprimitive_of_prime_gt_half_le_sub_three hΔprim
          (by decide : Nat.Prime 7) (by rw [Fintype.card_coe, hΔ11]; decide)
          (by rw [Fintype.card_coe, hΔ11]; decide) h7Δ
      exact hasHomogeneousSubfactorPair_of_orbit_restrict_ge_right (by decide) hAG hFact
        hΔstab (by omega) (by omega) (by omega) (by omega) hAΔ


end DegreeElevenTwelve

end Equiv.Perm
