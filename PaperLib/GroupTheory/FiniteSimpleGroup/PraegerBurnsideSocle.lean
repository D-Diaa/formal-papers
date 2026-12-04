module

public import PaperLib.GroupTheory.FiniteSimpleGroup.PraegerSocleAction
public import Mathlib.GroupTheory.GroupAction.MultipleTransitivity
public import Mathlib.GroupTheory.PGroup

import Mathlib.GroupTheory.Perm.Cycle.Type

/-!
# Goursat–Scott Subdirect Classification and Burnside's 2-Transitive Socle Theorem

This module proves two (under standard Lean axioms) structural results used to eliminate compound
diagonal (`CD`) and
holomorph compound (`HC`) actions in Praeger's theorem on finite quasiprimitive 2-arc-transitive
graphs:

1. **Goursat–Scott subdirect product classification** (`PraegerSocle.exists_diagReps_of_subdirect`):
   every subdirect subgroup $H \le T^\ell$ of a finite power of a finite nonabelian simple group $T$
   partitions $\mathrm{Fin}\,\ell$ into diagonal equivalence classes with a set of representatives
   $S \subseteq \mathrm{Fin}\,\ell$ such that projection onto $S$ restricts to an isomorphism
   $H \simeq^* (S \to T)$.
2. **Burnside's 2-transitive socle theorem**
   (`PraegerSocle.not_isMultiplyPretransitive_two_of_compound_minNormal`): a finite faithful
   2-transitive permutation group cannot possess a minimal normal subgroup isomorphic to $T^k$
   with $k \ge 2$ and $T$ nonabelian simple.
-/

public section

namespace PraegerSocle

/-! ### 1. Distinct element orders in finite nonabelian simple groups -/

section NonabelianSimpleOrders

/-- Every finite nonabelian simple group has at least two nontrivial elements of distinct orders. -/
theorem exists_two_ne_orderOf_of_isNonabelianSimple {T : Type*} [Group T] [Finite T]
    [Group.IsNonabelianSimple T] :
    ∃ a b : T, a ≠ 1 ∧ b ≠ 1 ∧ orderOf a ≠ orderOf b := by
  have hcard_gt1 : 1 < Nat.card T := Finite.one_lt_card
  have hne1 : Nat.card T ≠ 1 := ne_of_gt hcard_gt1
  obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hne1
  have hnot_pgroup : ¬ IsPGroup p T := fun hP ↦ by
    have : Fact p.Prime := ⟨hp⟩
    have hnt : Nontrivial (Subgroup.center T) := hP.center_nontrivial
    obtain ⟨z, hz⟩ := exists_ne (1 : Subgroup.center T)
    have hbot : Subgroup.center T = ⊥ := Group.IsNonabelianSimple.center_eq_bot (T := T)
    have hz1 : z.1 = 1 := Subgroup.mem_bot.mp (hbot ▸ z.2)
    exact hz (Subtype.ext hz1)
  have hnot_pow : ∀ k : ℕ, Nat.card T ≠ p ^ k := fun k hk ↦
    hnot_pgroup (IsPGroup.of_card hk)
  have hother : ∃ q : ℕ, q.Prime ∧ q ≠ p ∧ q ∣ Nat.card T := by
    by_contra hall
    push Not at hall
    have hfac : ∀ q ∈ (Nat.card T).primeFactors, q = p := fun q hq ↦ by
      by_contra hqp
      exact hall q (Nat.prime_of_mem_primeFactors hq) hqp (Nat.dvd_of_mem_primeFactors hq)
    have hpow := Nat.eq_prime_pow_of_unique_prime_dvd (Nat.card_pos.ne') fun {q} hq hdvd ↦
      hfac q (Nat.mem_primeFactors.mpr ⟨hq, hdvd, Nat.card_pos.ne'⟩)
    exact hnot_pow _ hpow
  obtain ⟨q, hq, hqp, hqdvd⟩ := hother
  have : Fact p.Prime := ⟨hp⟩
  have : Fact q.Prime := ⟨hq⟩
  obtain ⟨a, ha⟩ := exists_prime_orderOf_dvd_card' (G := T) p hpdvd
  obtain ⟨b, hb⟩ := exists_prime_orderOf_dvd_card' (G := T) q hqdvd
  refine ⟨a, b, ?_, ?_, ?_⟩
  · intro ha1; rw [ha1, orderOf_one] at ha; exact hp.ne_one ha.symm
  · intro hb1; rw [hb1, orderOf_one] at hb; exact hq.ne_one hb.symm
  · rw [ha, hb]; exact hqp.symm

/-- Any finite nonabelian simple group has cardinality at least $3$. -/
lemma three_le_natCard_of_isNonabelianSimple {T : Type*} [Group T] [Finite T]
    [Group.IsNonabelianSimple T] : 3 ≤ Nat.card T := by
  obtain ⟨a, b, ha1, hb1, hab⟩ := exists_two_ne_orderOf_of_isNonabelianSimple (T := T)
  have hab_ne : a ≠ b := fun h ↦ hab (congrArg orderOf h)
  let _ : Fintype T := Fintype.ofFinite T
  let _ : DecidableEq T := Classical.decEq T
  rw [Nat.card_eq_fintype_card]
  have hsub : ({1, a, b} : Finset T) ⊆ Finset.univ := Finset.subset_univ _
  have hcard3 : ({1, a, b} : Finset T).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [hab_ne]
    · simp [ha1.symm, hb1.symm]
  exact hcard3 ▸ Finset.card_le_card hsub

/-- Arithmetic inequality $k(q - 1) < q^{k - 1} - 1$ for all $k \ge 3$ and $q \ge 3$. -/
lemma mul_pred_lt_pow_pred {k q : ℕ} (hk : 3 ≤ k) (hq : 3 ≤ q) :
    k * (q - 1) < q ^ (k - 1) - 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  induction m with
  | zero =>
    simp only [add_zero, show (3 : ℕ) - 1 = 2 from rfl]
    have hq1 : 1 ≤ q := by omega
    have hq2 : 1 ≤ q ^ 2 := by nlinarith
    zify [hq1, hq2]
    nlinarith
  | succ m ih =>
    have hprev : 3 ≤ 3 + m := by omega
    have hih := ih hprev
    have hpow_ge : q ≤ q ^ (3 + m - 1) := by
      calc q = q ^ 1 := (pow_one q).symm
        _ ≤ q ^ (3 + m - 1) := Nat.pow_le_pow_right (by omega) (by omega)
    have hsub1 : 3 + (m + 1) - 1 = (3 + m - 1) + 1 := by omega
    rw [hsub1, pow_succ]
    have h1 : 1 ≤ q := by omega
    have h2 : 1 ≤ q ^ (3 + m - 1) := by omega
    have h3 : 1 ≤ q ^ (3 + m - 1) * q := by nlinarith
    zify [h1, h2, h3] at hih ⊢
    nlinarith

end NonabelianSimpleOrders

/-! ### 2. Goursat–Scott classification of subdirect products of simple groups -/

section SubdirectClassification

private lemma hom_eq_one_of_forall_single {ι T : Type*} [DecidableEq ι] [Finite ι] [Group T]
    (ψ : (ι → T) →* T) (g : ι → T)
    (h : ∀ i : ι, ψ (fun r ↦ if r = i then g i else 1) = 1) :
    ψ g = 1 := by
  let _ : Fintype ι := Fintype.ofFinite ι
  have hgen : ∀ (A : Finset ι) (f : ι → T),
      (∀ i ∉ A, f i = 1) → (∀ i : ι, ψ (fun r ↦ if r = i then f i else 1) = 1) → ψ f = 1 := by
    intro A
    induction A using Finset.induction with
    | empty =>
      intro f hf _
      have hf1 : f = 1 := funext fun i ↦ hf i (Finset.notMem_empty i)
      rw [hf1, map_one]
    | @insert a A haA ih =>
      intro f hf hψ
      let f₁ : ι → T := fun r ↦ if r = a then f a else 1
      let f₂ : ι → T := fun r ↦ if r = a then 1 else f r
      have hmul : f = f₁ * f₂ := funext fun r ↦ by
        simp only [Pi.mul_apply, f₁, f₂]
        by_cases hra : r = a
        · subst hra; simp
        · simp [hra]
      have hf₂_out : ∀ i ∉ A, f₂ i = 1 := fun i hiA ↦ by
        simp only [f₂]
        split_ifs with hia
        · rfl
        · exact hf i (fun hm ↦ by
            rcases Finset.mem_insert.mp hm with rfl | hmA
            · exact hia rfl
            · exact hiA hmA)
      have hf₂_single : ∀ i : ι, ψ (fun r ↦ if r = i then f₂ i else 1) = 1 := fun i ↦ by
        by_cases hia : i = a
        · subst hia
          have h1 : (fun r : ι ↦ if r = i then f₂ i else 1) = 1 := funext fun r ↦ by
            simp [f₂]
          rw [h1, map_one]
        · have hEq : (fun r : ι ↦ if r = i then f₂ i else 1) =
              (fun r : ι ↦ if r = i then f i else 1) := funext fun r ↦ by
            simp [f₂, hia]
          rw [hEq]; exact hψ i
      rw [hmul, map_mul, hψ a, ih f₂ hf₂_out hf₂_single, one_mul]
  exact hgen Finset.univ g (fun _ hmem ↦ False.elim (hmem (Finset.mem_univ _))) h

section DiagRelBasic

variable {T : Type*} [Group T] {ℓ : ℕ}

/-- Two coordinates $i, j \in \mathrm{Fin}\,\ell$ are diagonally linked in $H \le T^\ell$ if there
is an automorphism $\varphi \in \mathrm{Aut}(T)$ with $h_j = \varphi(h_i)$ for all $h \in H$. -/
def DiagRel (H : Subgroup (Fin ℓ → T)) (i j : Fin ℓ) : Prop :=
  ∃ φ : MulAut T, ∀ h ∈ H, h j = φ (h i)

theorem diagRel_iff {H : Subgroup (Fin ℓ → T)} {i j : Fin ℓ} :
    DiagRel H i j ↔ ∃ φ : MulAut T, ∀ h ∈ H, h j = φ (h i) := Iff.rfl

lemma diagRel_refl (H : Subgroup (Fin ℓ → T)) (i : Fin ℓ) : DiagRel H i i :=
  ⟨MulEquiv.refl T, fun _ _ ↦ rfl⟩

lemma diagRel_symm {H : Subgroup (Fin ℓ → T)} {i j : Fin ℓ} (h : DiagRel H i j) :
    DiagRel H j i := by
  obtain ⟨φ, hφ⟩ := h
  exact ⟨φ.symm, fun x hx ↦ by rw [hφ x hx, φ.symm_apply_apply]⟩

lemma diagRel_trans {H : Subgroup (Fin ℓ → T)} {i j k : Fin ℓ}
    (hij : DiagRel H i j) (hjk : DiagRel H j k) : DiagRel H i k := by
  obtain ⟨φ₁, hφ₁⟩ := hij
  obtain ⟨φ₂, hφ₂⟩ := hjk
  exact ⟨φ₁.trans φ₂, fun x hx ↦ by rw [hφ₂ x hx, hφ₁ x hx]; rfl⟩

end DiagRelBasic

variable {T : Type*} [Group T] [Finite T] [Group.IsNonabelianSimple T] {ℓ : ℕ}

/-- If $H \le T^\ell$ has surjective coordinate projections and $S \subseteq \mathrm{Fin}\,\ell$
contains no two diagonally linked distinct indices, then $H$ projects surjectively onto
$S \to T$. -/
theorem subdirect_surj_of_pairwise_not_diagRel (H : Subgroup (Fin ℓ → T))
    (hsurj : ∀ (i : Fin ℓ) (t : T), ∃ h ∈ H, h i = t) :
    ∀ S : Finset (Fin ℓ),
      (∀ i ∈ S, ∀ j ∈ S, DiagRel H i j → i = j) →
      ∀ f : S → T, ∃ h ∈ H, ∀ s : S, h s.1 = f s := by
  intro S
  induction S using Finset.induction with
  | empty =>
    intro _ f
    exact ⟨1, H.one_mem, fun s ↦ False.elim (Finset.notMem_empty s.1 s.2)⟩
  | @insert j S hjS ih =>
    intro hpair f
    have hpairS : ∀ a ∈ S, ∀ b ∈ S, DiagRel H a b → a = b := fun a ha b hb hrel ↦
      hpair a (Finset.mem_insert_of_mem ha) b (Finset.mem_insert_of_mem hb) hrel
    have hsurjS : ∀ g : S → T, ∃ h ∈ H, ∀ s : S, h s.1 = g s := ih hpairS
    let U : Subgroup T :=
      { carrier := {t : T | ∃ h ∈ H, (∀ i ∈ S, h i = 1) ∧ h j = t}
        one_mem' := ⟨1, H.one_mem, fun _ _ ↦ rfl, rfl⟩
        mul_mem' := fun {a b} ⟨ha, haH, haS, haj⟩ ⟨hb, hbH, hbS, hbj⟩ ↦
          ⟨ha * hb, H.mul_mem haH hbH, fun i hi ↦ by simp [haS i hi, hbS i hi],
            by simp [haj, hbj]⟩
        inv_mem' := fun {a} ⟨ha, haH, haS, haj⟩ ↦
          ⟨ha⁻¹, H.inv_mem haH, fun i hi ↦ by simp [haS i hi], by simp [haj]⟩ }
    have hUnorm : U.Normal := ⟨fun t ⟨h, hhH, hhS, hhj⟩ s ↦ by
      obtain ⟨y, hyH, hyj⟩ := hsurj j s
      refine ⟨y * h * y⁻¹, H.mul_mem (H.mul_mem hyH hhH) (H.inv_mem hyH), fun i hi ↦ ?_, ?_⟩
      · simp [hhS i hi]
      · simp [hyj, hhj]⟩
    have hUtop : U = ⊤ := by
      rcases (IsSimpleGroup.eq_bot_or_eq_top_of_normal U) with hbot | htop
      · exfalso
        have huniq : ∀ h₁ ∈ H, ∀ h₂ ∈ H, (∀ i ∈ S, h₁ i = h₂ i) → h₁ j = h₂ j := by
          intro h₁ h₁H h₂ h₂H hEq
          have hmem : (h₁⁻¹ * h₂) j ∈ U :=
            ⟨h₁⁻¹ * h₂, H.mul_mem (H.inv_mem h₁H) h₂H,
              fun i hi ↦ by simp [hEq i hi], rfl⟩
          rw [hbot, Subgroup.mem_bot] at hmem
          simp only [Pi.mul_apply, Pi.inv_apply] at hmem
          exact inv_mul_eq_one.mp hmem
        let ψfun : (S → T) → T := fun g ↦ (hsurjS g).choose j
        have hψ_spec : ∀ (h : Fin ℓ → T), h ∈ H → h j = ψfun (fun s : S ↦ h s.1) := by
          intro h hhH
          have hch := (hsurjS (fun s : S ↦ h s.1)).choose_spec
          exact huniq h hhH _ hch.1 fun i hi ↦ (hch.2 ⟨i, hi⟩).symm
        let ψ : (S → T) →* T :=
          { toFun := ψfun
            map_one' := by
              have h1 := hψ_spec 1 H.one_mem
              simpa [show (fun s : S ↦ (1 : Fin ℓ → T) s.1) = 1 from rfl] using h1.symm
            map_mul' := fun g₁ g₂ ↦ by
              obtain ⟨h₁, h₁H, h₁S⟩ := hsurjS g₁
              obtain ⟨h₂, h₂H, h₂S⟩ := hsurjS g₂
              have h12 := hψ_spec (h₁ * h₂) (H.mul_mem h₁H h₂H)
              have h1 := hψ_spec h₁ h₁H
              have h2 := hψ_spec h₂ h₂H
              have hg1 : (fun s : S ↦ h₁ s.1) = g₁ := funext h₁S
              have hg2 : (fun s : S ↦ h₂ s.1) = g₂ := funext h₂S
              have hg12 : (fun s : S ↦ (h₁ * h₂) s.1) = g₁ * g₂ := funext fun s ↦ by
                simp [h₁S s, h₂S s]
              rw [hg12] at h12; rw [hg1] at h1; rw [hg2] at h2
              rw [← h12, Pi.mul_apply, h1, h2] }
        have hψ_surj : Function.Surjective ψ := fun t ↦ by
          obtain ⟨h, hhH, hhj⟩ := hsurj j t
          exact ⟨fun s : S ↦ h s.1, (hψ_spec h hhH).symm.trans hhj⟩
        let emb (s : S) : T →* (S → T) :=
          { toFun := fun t r ↦ if r = s then t else 1
            map_one' := funext fun _ ↦ ite_self _
            map_mul' := fun a b ↦ funext fun _ ↦ by
              simp only [Pi.mul_apply]; split_ifs <;> simp }
        have hex_ne : ∃ s₀ : S, (ψ.comp (emb s₀)).range ≠ ⊥ := by
          by_contra hall
          push Not at hall
          have htriv : ∀ g : S → T, ψ g = 1 := fun g ↦
            hom_eq_one_of_forall_single ψ g fun s ↦ by
              have hm : ψ (emb s (g s)) ∈ (ψ.comp (emb s)).range := ⟨g s, rfl⟩
              rw [hall s, Subgroup.mem_bot] at hm
              exact hm
          obtain ⟨t, ht⟩ := exists_ne (1 : T)
          obtain ⟨g, hg⟩ := hψ_surj t
          exact ht (hg.symm.trans (htriv g))
        obtain ⟨s₀, hs₀⟩ := hex_ne
        have hs₀_norm : (ψ.comp (emb s₀)).range.Normal := ⟨fun x ⟨t, ht⟩ y ↦ by
          obtain ⟨g, rfl⟩ := hψ_surj y
          refine ⟨g s₀ * t * (g s₀)⁻¹, ?_⟩
          have hconj : emb s₀ (g s₀ * t * (g s₀)⁻¹) = g * emb s₀ t * g⁻¹ := funext fun r ↦ by
            simp only [emb, MonoidHom.coe_mk, OneHom.coe_mk, Pi.mul_apply, Pi.inv_apply]
            split_ifs with hrs
            · subst hrs; rfl
            · group
          change ψ (emb s₀ (g s₀ * t * (g s₀)⁻¹)) = ψ g * x * (ψ g)⁻¹
          rw [hconj, map_mul, map_mul, map_inv, ← ht]; rfl⟩
        have hs₀_top : (ψ.comp (emb s₀)).range = ⊤ :=
          (IsSimpleGroup.eq_bot_or_eq_top_of_normal _).resolve_left hs₀
        have hother_one : ∀ (s : S), s ≠ s₀ → ∀ t : T, ψ (emb s t) = 1 := fun s hne t ↦ by
          have hZ : ψ (emb s t) ∈ Subgroup.center T := Subgroup.mem_center_iff.mpr fun u ↦ by
            have hu : u ∈ (ψ.comp (emb s₀)).range := hs₀_top ▸ Subgroup.mem_top u
            obtain ⟨v, rfl⟩ := hu
            have hcomm : emb s₀ v * emb s t = emb s t * emb s₀ v := funext fun r ↦ by
              simp only [emb, MonoidHom.coe_mk, OneHom.coe_mk, Pi.mul_apply]
              split_ifs with h1 h2
              · exfalso; exact hne (h2.symm.trans h1)
              · simp
              · simp
              · simp
            change ψ (emb s₀ v) * ψ (emb s t) = ψ (emb s t) * ψ (emb s₀ v)
            rw [← map_mul, ← map_mul, hcomm]
          rw [Group.IsNonabelianSimple.center_eq_bot (T := T), Subgroup.mem_bot] at hZ
          exact hZ
        have hψ_eq : ∀ g : S → T, ψ g = ψ (emb s₀ (g s₀)) := fun g ↦ by
          let g' : S → T := (emb s₀ (g s₀))⁻¹ * g
          have hg'1 : ψ g' = 1 := hom_eq_one_of_forall_single ψ g' fun s ↦ by
            by_cases hs : s = s₀
            · subst hs
              have hval : g' s = 1 := by simp [g', emb]
              have hfn : (fun r ↦ if r = s then g' s else 1) = 1 := funext fun r ↦ by
                simp [hval]
              rw [hfn, map_one]
            · exact hother_one s hs (g' s)
          have hmul : g = emb s₀ (g s₀) * g' := (mul_inv_cancel_left _ _).symm
          conv_lhs => rw [hmul]
          rw [map_mul, hg'1, mul_one]
        have hsurj_φ : Function.Surjective (ψ.comp (emb s₀)) := fun t ↦ by
          have ht : t ∈ (ψ.comp (emb s₀)).range := hs₀_top ▸ Subgroup.mem_top t
          exact ht
        have hbij_φ : Function.Bijective (ψ.comp (emb s₀)) :=
          ⟨Finite.injective_iff_surjective.mpr hsurj_φ, hsurj_φ⟩
        let φ : MulAut T := MulEquiv.ofBijective (ψ.comp (emb s₀)) hbij_φ
        have hrel : DiagRel H s₀.1 j := ⟨φ, fun h hhH ↦ by
          rw [hψ_spec h hhH]
          exact hψ_eq (fun s : S ↦ h s.1)⟩
        have heq : s₀.1 = j := hpair s₀.1 (Finset.mem_insert_of_mem s₀.2)
          j (Finset.mem_insert_self j S) hrel
        exact hjS (heq ▸ s₀.2)
      · exact htop
    obtain ⟨h₀, h₀H, h₀S⟩ := hsurjS (fun s : S ↦ f ⟨s.1, Finset.mem_insert_of_mem s.2⟩)
    have htU : (h₀ j)⁻¹ * f ⟨j, Finset.mem_insert_self j S⟩ ∈ U :=
      hUtop ▸ Subgroup.mem_top _
    obtain ⟨u, huH, huS, huj⟩ := htU
    refine ⟨h₀ * u, H.mul_mem h₀H huH, fun s ↦ ?_⟩
    rcases Finset.mem_insert.mp s.2 with hEq | hsS
    · have hs : s = ⟨j, Finset.mem_insert_self j S⟩ := Subtype.ext hEq
      rw [hs, Pi.mul_apply, huj, mul_inv_cancel_left]
    · simp only [Pi.mul_apply, huS s.1 hsS, mul_one]
      exact h₀S ⟨s.1, hsS⟩

/-- Goursat–Scott classification for a subdirect subgroup $H \le T^\ell$ ($T$ finite nonabelian
simple): there exist diagonal class representatives $S \subseteq \mathrm{Fin}\,\ell$, a class map
`rep : Fin ℓ → S`, and automorphisms `φ : Fin ℓ → MulAut T` such that $H$ is isomorphic to
$S \to T$ via projection onto $S$ and $h_i = \varphi_i(h_{\mathrm{rep}(i)})$ for all $h \in H$. -/
theorem exists_diagReps_of_subdirect (H : Subgroup (Fin ℓ → T))
    (hsurj : ∀ (i : Fin ℓ) (t : T), ∃ h ∈ H, h i = t) :
    ∃ (S : Finset (Fin ℓ)) (rep : Fin ℓ → S) (φ : Fin ℓ → MulAut T),
      (∀ s : S, rep s.1 = s) ∧
      (∀ i : Fin ℓ, ∀ h ∈ H, h i = φ i (h (rep i).1)) ∧
      (∀ i j : Fin ℓ, DiagRel H i j ↔ rep i = rep j) ∧
      Function.Bijective (fun h : H ↦ fun s : S ↦ h.1 s.1) := by
  classical
  have hexS : ∃ S : Finset (Fin ℓ),
      (∀ i ∈ S, ∀ j ∈ S, DiagRel H i j → i = j) ∧
      (∀ i : Fin ℓ, ∃ s ∈ S, DiagRel H s i) := by
    have hgen : ∀ A : Finset (Fin ℓ), ∃ S : Finset (Fin ℓ),
        (∀ i ∈ S, ∀ j ∈ S, DiagRel H i j → i = j) ∧
        (∀ i ∈ A, ∃ s ∈ S, DiagRel H s i) := by
      intro A
      induction A using Finset.induction with
      | empty => exact ⟨∅, fun _ h ↦ False.elim (Finset.notMem_empty _ h),
          fun _ h ↦ False.elim (Finset.notMem_empty _ h)⟩
      | @insert a A _ ih =>
        obtain ⟨S, hpair, hcov⟩ := ih
        by_cases hex : ∃ s ∈ S, DiagRel H s a
        · refine ⟨S, hpair, fun i hi ↦ ?_⟩
          rcases Finset.mem_insert.mp hi with rfl | hiA
          · exact hex
          · exact hcov i hiA
        · refine ⟨insert a S, fun i hi j hj hrel ↦ ?_, fun i hi ↦ ?_⟩
          · rcases Finset.mem_insert.mp hi with rfl | hiS
            · rcases Finset.mem_insert.mp hj with rfl | hjS
              · rfl
              · exact False.elim (hex ⟨j, hjS, diagRel_symm hrel⟩)
            · rcases Finset.mem_insert.mp hj with rfl | hjS
              · exact False.elim (hex ⟨i, hiS, hrel⟩)
              · exact hpair i hiS j hjS hrel
          · rcases Finset.mem_insert.mp hi with rfl | hiA
            · exact ⟨i, Finset.mem_insert_self i S, diagRel_refl H i⟩
            · obtain ⟨s, hsS, hsi⟩ := hcov i hiA
              exact ⟨s, Finset.mem_insert_of_mem hsS, hsi⟩
    obtain ⟨S, hpair, hcov⟩ := hgen Finset.univ
    exact ⟨S, hpair, fun i ↦ hcov i (Finset.mem_univ i)⟩
  obtain ⟨S, hpair, hcov⟩ := hexS
  have hcov' : ∀ i : Fin ℓ, ∃ s : S, DiagRel H s.1 i := fun i ↦ by
    obtain ⟨s, hs, hrel⟩ := hcov i; exact ⟨⟨s, hs⟩, hrel⟩
  choose rep hrep using hcov'
  have hrep_self : ∀ s : S, rep s.1 = s := fun s ↦
    Subtype.ext (hpair (rep s.1).1 (rep s.1).2 s.1 s.2 (hrep s.1))
  have hrep_iff : ∀ i j : Fin ℓ, DiagRel H i j ↔ rep i = rep j := fun i j ↦
    ⟨fun hij ↦ Subtype.ext (hpair (rep i).1 (rep i).2 (rep j).1 (rep j).2
        (diagRel_trans (hrep i) (diagRel_trans hij (diagRel_symm (hrep j))))),
      fun hEq ↦ diagRel_trans (diagRel_symm (hrep i)) (hEq ▸ hrep j)⟩
  choose φ hφ using hrep
  refine ⟨S, rep, φ, hrep_self, hφ, hrep_iff, ?_, ?_⟩
  · intro h₁ h₂ hEq
    apply Subtype.ext; funext i
    have hrep_eq : h₁.1 (rep i).1 = h₂.1 (rep i).1 := congrFun hEq (rep i)
    rw [hφ i h₁.1 h₁.2, hφ i h₂.1 h₂.2, hrep_eq]
  · intro f
    obtain ⟨h, hhH, hhf⟩ := subdirect_surj_of_pairwise_not_diagRel H hsurj S hpair f
    exact ⟨⟨h, hhH⟩, funext hhf⟩

end SubdirectClassification

/-! ### 3. Burnside's 2-transitive socle theorem -/

section BurnsideTwoTransitiveSocle

/-- A finite faithful 2-transitive permutation group $(M, \Delta)$ cannot contain a minimal normal
subgroup isomorphic to $T^k$ with $k \ge 2$ and $T$ finite nonabelian simple. -/
theorem not_isMultiplyPretransitive_two_of_compound_minNormal {M Δ T : Type*}
    [Group M] [Finite M] [MulAction M Δ] [FaithfulSMul M Δ] [Nontrivial Δ]
    [Group T] [Finite T] [Group.IsNonabelianSimple T]
    (h2 : MulAction.IsMultiplyPretransitive M Δ 2)
    {K : Subgroup M} (hKmin : PaperLib.Subgroup.IsMinimalNormal K)
    {k : ℕ} (hk : 2 ≤ k) (e : K ≃* (Fin k → T)) : False := by
  have hPrim : MulAction.IsPreprimitive M Δ := MulAction.isPreprimitive_of_is_two_pretransitive h2
  have _ : K.Normal := hKmin.normal
  have hKnorm : K.Normal := hKmin.normal
  have hKtrans : MulAction.IsPretransitive K Δ :=
    hPrim.isQuasiPreprimitive.isPretransitive_of_normal fun hfix ↦
      hKmin.ne_bot <| eq_bot_iff.mpr fun x hx ↦ Subgroup.mem_bot.mpr <|
        eq_of_smul_eq_smul (α := Δ) fun δ ↦ by
          have hδ : δ ∈ MulAction.fixedPoints K Δ := hfix ▸ Set.mem_univ δ
          exact (hδ ⟨x, hx⟩).trans (one_smul M δ).symm
  obtain ⟨α⟩ := ‹Nontrivial Δ›.to_nonempty
  have _ : Finite Δ := Finite.of_surjective (fun x : K ↦ x.1 • α) fun δ ↦
    hKtrans.exists_smul_eq α δ
  let P : Subgroup M := MulAction.stabilizer M α
  have hPmax : IsCoatom P :=
    (MulAction.isPreprimitive_iff_isPretransitive_and_isCoatom_stabilizer M α).mp hPrim |>.2
  have h2_stab : ∀ {x y : Δ}, x ≠ α → y ≠ α → ∃ p : P, p.1 • x = y := fun hx hy ↦ by
    obtain ⟨g, hgα, hgxy⟩ := (MulAction.is_two_pretransitive_iff.mp h2) hx.symm hy.symm
    exact ⟨⟨g, hgα⟩, hgxy⟩
  obtain ⟨act, hact, hKker, hTrans⟩ := exists_coordFactor_action_of_isMinimalNormal hKmin e
  have hTransP : MulAction.IsPretransitive (act.comp P.subtype).range (Fin k) := ⟨fun i j ↦ by
    obtain ⟨⟨_, ⟨g, rfl⟩⟩, hg⟩ := hTrans.exists_smul_eq i j
    obtain ⟨x, hx⟩ := hKtrans.exists_smul_eq (g • α) α
    have hpg : x.1 * g ∈ P := by change (x.1 * g) • α = α; rw [mul_smul]; exact hx
    refine ⟨⟨act (x.1 * g), ⟨⟨x.1 * g, hpg⟩, rfl⟩⟩, ?_⟩
    have hx1 : act x.1 = 1 := MonoidHom.mem_ker.mp (hKker x.2)
    change act (x.1 * g) i = j
    have hg' : act g i = j := hg
    simpa only [map_mul, hx1, one_mul] using hg'⟩
  let Kα : Subgroup K := P.subgroupOf K
  let H : Subgroup (Fin k → T) := Kα.map e.toMonoidHom
  have hmemH : ∀ x : K, e x ∈ H ↔ x.1 ∈ P := fun x ↦ by
    simp only [H, Kα, Subgroup.mem_map, MulEquiv.coe_toMonoidHom, Subgroup.mem_subgroupOf]
    exact ⟨fun ⟨y, hy, hEq⟩ ↦ e.injective hEq ▸ hy, fun hx ↦ ⟨x, hx, rfl⟩⟩
  have hH_ne_top : H ≠ ⊤ := fun htop ↦ by
    have hK_le_P : K ≤ P := fun x hx ↦ by
      have hm : e ⟨x, hx⟩ ∈ H := htop ▸ Subgroup.mem_top _
      exact (hmemH ⟨x, hx⟩).mp hm
    have hK_fix : ∀ x ∈ K, ∀ δ : Δ, x • δ = δ := fun x hx δ ↦ by
      obtain ⟨g, rfl⟩ := hPrim.toIsPretransitive.exists_smul_eq α δ
      have hconj : g⁻¹ * x * g ∈ P := hK_le_P (by
        simpa only [inv_inv] using hKnorm.conj_mem x hx g⁻¹)
      have h1 : (g⁻¹ * x * g) • α = α := hconj
      calc x • (g • α) = g • ((g⁻¹ * x * g) • α) := by
            rw [← mul_smul, ← mul_smul]; congr 1; group
        _ = g • α := by rw [h1]
    have hK_nt : Nontrivial K := by
      obtain ⟨t, ht⟩ := exists_ne (1 : T)
      refine ⟨⟨e.symm (fun _ ↦ t), 1, fun hEq ↦ ht ?_⟩⟩
      have h1 := congrFun (congrArg e hEq) ⟨0, by omega⟩
      simpa using h1
    obtain ⟨x, hx⟩ := exists_ne (1 : K)
    exact hx (Subtype.ext (eq_of_smul_eq_smul (α := Δ) fun δ ↦ by
      rw [Subgroup.coe_one, one_smul]; exact hK_fix x.1 x.2 δ))
  have hconj_Kα : ∀ (p : P) (x : K),
      x.1 ∈ P → p.1 * x.1 * p.1⁻¹ ∈ P := fun p x hx ↦ by
    change (p.1 * x.1 * p.1⁻¹) • α = α
    have hp : p.1 • α = α := p.2
    have hpinv : p.1⁻¹ • α = α := by
      calc p.1⁻¹ • α = p.1⁻¹ • (p.1 • α) := by rw [hp]
        _ = α := inv_smul_smul p.1 α
    rw [mul_smul, mul_smul, hpinv]
    have hx' : x.1 • α = α := hx
    rw [hx', hp]
  -- Case 1: Kα = ⊥ (K is regular on Δ)
  by_cases hKα_bot : Kα = ⊥
  · obtain ⟨a, b, ha1, hb1, hab⟩ := exists_two_ne_orderOf_of_isNonabelianSimple (T := T)
    let i₀ : Fin k := ⟨0, by omega⟩
    let xa : K := ⟨coordHom e i₀ a, coordSubgroup_le e i₀ ⟨a, rfl⟩⟩
    let xb : K := ⟨coordHom e i₀ b, coordSubgroup_le e i₀ ⟨b, rfl⟩⟩
    have hxa_ne : xa.1 • α ≠ α := fun hfix ↦ ha1 <| by
      have hm : xa ∈ Kα := hfix
      rw [hKα_bot, Subgroup.mem_bot] at hm
      exact coordHom_injective e i₀ ((congrArg Subtype.val hm).trans (map_one _).symm)
    have hxb_ne : xb.1 • α ≠ α := fun hfix ↦ hb1 <| by
      have hm : xb ∈ Kα := hfix
      rw [hKα_bot, Subgroup.mem_bot] at hm
      exact coordHom_injective e i₀ ((congrArg Subtype.val hm).trans (map_one _).symm)
    obtain ⟨p, hp⟩ := h2_stab hxa_ne hxb_ne
    have hconj_eq : p.1 * xa.1 * p.1⁻¹ = xb.1 := by
      let c : K := ⟨p.1 * xa.1 * p.1⁻¹, hKnorm.conj_mem xa.1 xa.2 p.1⟩
      have hfix : (xb⁻¹ * c).1 • α = α := by
        have hpα : p.1 • α = α := p.2
        have hpinv : p.1⁻¹ • α = α := by
          calc p.1⁻¹ • α = p.1⁻¹ • (p.1 • α) := by rw [hpα]
            _ = α := inv_smul_smul p.1 α
        have hcα : c.1 • α = xb.1 • α := by
          change (p.1 * xa.1 * p.1⁻¹) • α = xb.1 • α
          rw [mul_smul, mul_smul, hpinv, hp]
        change (xb.1⁻¹ * c.1) • α = α
        rw [mul_smul, hcα, inv_smul_smul]
      have hm : xb⁻¹ * c ∈ Kα := hfix
      rw [hKα_bot, Subgroup.mem_bot] at hm
      exact (congrArg Subtype.val (inv_mul_eq_one.mp hm)).symm
    have hord_eq : orderOf xa.1 = orderOf xb.1 := by
      rw [← hconj_eq]
      exact ((MulAut.conj p.1).orderOf_eq xa.1).symm
    have hord_a : orderOf xa.1 = orderOf a :=
      orderOf_injective (coordHom e i₀) (coordHom_injective e i₀) a
    have hord_b : orderOf xb.1 = orderOf b :=
      orderOf_injective (coordHom e i₀) (coordHom_injective e i₀) b
    exact hab (hord_a.symm.trans (hord_eq.trans hord_b))
  -- Case 2: some coordinate projection of H is a proper subgroup of T
  · by_cases hprop : ∃ i₀ : Fin k, (H.map (Pi.evalMonoidHom (fun _ : Fin k ↦ T) i₀)) ≠ ⊤
    · let Li (i : Fin k) : Subgroup T := H.map (Pi.evalMonoidHom (fun _ : Fin k ↦ T) i)
      let L : Subgroup M :=
        (Subgroup.pi Set.univ fun i ↦ Li i).map (K.subtype.comp e.symm.toMonoidHom)
      have hL_mem : ∀ x : K, x.1 ∈ L ↔ ∀ i : Fin k, e x i ∈ Li i := fun x ↦ by
        simp only [L, Subgroup.mem_map, MonoidHom.coe_comp, Subgroup.coe_subtype,
          MulEquiv.coe_toMonoidHom, Function.comp_apply, Subgroup.mem_pi, Set.mem_univ,
          forall_true_left]
        refine ⟨fun ⟨f, hf, hfx⟩ ↦ ?_, fun hx ↦ ⟨e x, hx, by simp⟩⟩
        have hxe : e x = f := by
          have : e.symm f = x := Subtype.ext hfx
          rw [← this, e.apply_symm_apply]
        rw [hxe]; exact hf
      have hL_le_K : L ≤ K := by
        rintro _ ⟨f, _, rfl⟩; exact (e.symm f).2
      have hKα_le_L : ∀ x : K, x.1 ∈ P → x.1 ∈ L := fun x hx ↦
        (hL_mem x).mpr fun i ↦ ⟨e x, (hmemH x).mpr hx, rfl⟩
      have hP_norm_L : ∀ (p : P) (x : M), x ∈ L → p.1 * x * p.1⁻¹ ∈ L := fun p x hx ↦ by
        have hxK : x ∈ K := hL_le_K hx
        let y : K := ⟨p.1 * x * p.1⁻¹, hKnorm.conj_mem x hxK p.1⟩
        refine (hL_mem y).mpr fun j ↦ ?_
        let i := (act p.1)⁻¹ j
        have hmap : (coordSubgroup e i).map (MulAut.conj p.1).toMonoidHom = coordSubgroup e j := by
          rw [hact p.1 i]; simp [i]
        have hxi : e ⟨x, hxK⟩ i ∈ Li i := (hL_mem ⟨x, hxK⟩).mp hx i
        obtain ⟨u, huH, hui⟩ := hxi
        have hui' : u i = e ⟨x, hxK⟩ i := hui
        let z : K := e.symm u
        have hzP : z.1 ∈ P := (hmemH z).mp (by simpa [z] using huH)
        have hdiff_i : e (z⁻¹ * ⟨x, hxK⟩) i = 1 := by
          simp only [z, map_mul, map_inv, Pi.mul_apply, Pi.inv_apply, e.apply_symm_apply, hui',
            inv_mul_cancel]
        have hconj_diff := eval_conj_eq_one_of_eval_eq_one e hmap hdiff_i
        let pz : K := ⟨p.1 * z.1 * p.1⁻¹, hKnorm.conj_mem z.1 z.2 p.1⟩
        have hpzP : pz.1 ∈ P := hconj_Kα p z hzP
        have hsplit : (⟨p.1 * (z⁻¹ * ⟨x, hxK⟩).1 * p.1⁻¹,
            hKnorm.conj_mem _ (z⁻¹ * ⟨x, hxK⟩).2 p.1⟩ : K) = pz⁻¹ * y := by
          apply Subtype.ext
          simp only [pz, y, Subgroup.coe_mul, Subgroup.coe_inv]; group
        rw [hsplit, map_mul, map_inv, Pi.mul_apply, Pi.inv_apply] at hconj_diff
        have hyj : e y j = e pz j := (inv_mul_eq_one.mp hconj_diff).symm
        rw [hyj]
        exact ⟨e pz, (hmemH pz).mpr hpzP, rfl⟩
      -- L ⊔ P is a proper subgroup of M containing P, so by maximality of P, L ≤ P!
      have hLP_eq : ∀ g ∈ L ⊔ P, ∃ l ∈ L, ∃ p ∈ P, g = l * p := fun g hg ↦ by
        let LP : Subgroup M :=
          { carrier := {x : M | ∃ l ∈ L, ∃ p ∈ P, x = l * p}
            one_mem' := ⟨1, L.one_mem, 1, P.one_mem, by simp⟩
            mul_mem' := fun {a b} ⟨l₁, hl₁, p₁, hp₁, ha⟩ ⟨l₂, hl₂, p₂, hp₂, hb⟩ ↦ by
              refine ⟨l₁ * (p₁ * l₂ * p₁⁻¹), L.mul_mem hl₁ (hP_norm_L ⟨p₁, hp₁⟩ l₂ hl₂),
                p₁ * p₂, P.mul_mem hp₁ hp₂, ?_⟩
              rw [ha, hb]; group
            inv_mem' := fun {a} ⟨l, hl, p, hp, ha⟩ ↦ by
              refine ⟨p⁻¹ * l⁻¹ * p, ?_, p⁻¹, P.inv_mem hp, ?_⟩
              · simpa only [inv_inv] using hP_norm_L ⟨p⁻¹, P.inv_mem hp⟩ l⁻¹ (L.inv_mem hl)
              · rw [ha]; group }
        have hle : L ⊔ P ≤ LP := sup_le
          (fun l hl ↦ ⟨l, hl, 1, P.one_mem, (mul_one l).symm⟩)
          (fun p hp ↦ ⟨1, L.one_mem, p, hp, (one_mul p).symm⟩)
        exact hle hg
      have hLP_ne_top : L ⊔ P ≠ ⊤ := fun htop ↦ by
        obtain ⟨i₀, hi₀⟩ := hprop
        have hnot_top : ∃ t : T, t ∉ Li i₀ := by
          by_contra hall; push Not at hall
          exact hi₀ (eq_top_iff.mpr fun t _ ↦ hall t)
        obtain ⟨t, ht⟩ := hnot_top
        let x : K := ⟨coordHom e i₀ t, coordSubgroup_le e i₀ ⟨t, rfl⟩⟩
        obtain ⟨l, hl, p, hp, hEq⟩ := hLP_eq x.1 (htop ▸ Subgroup.mem_top x.1)
        have hpK : p ∈ K := by
          have : p = l⁻¹ * x.1 := by rw [hEq]; group
          rw [this]; exact K.mul_mem (K.inv_mem (hL_le_K hl)) x.2
        have hpL : p ∈ L := hKα_le_L ⟨p, hpK⟩ hp
        have hxL : x.1 ∈ L := hEq ▸ L.mul_mem hl hpL
        have hxt : e x i₀ ∈ Li i₀ := (hL_mem x).mp hxL i₀
        rw [eval_coordHom_self] at hxt
        exact ht hxt
      have hL_le_P : L ≤ P := by
        have hEq : L ⊔ P = P := by
          by_contra hne
          exact hLP_ne_top (hPmax.2 (L ⊔ P) (lt_of_le_of_ne le_sup_right (Ne.symm hne)))
        exact le_sup_left.trans hEq.le
      -- Every Li i is a proper subgroup of T (by transitivity of P on Fin k)
      have hall_prop : ∀ j : Fin k, ∃ t : T, t ∉ Li j := fun j ↦ by
        obtain ⟨i₀, hi₀⟩ := hprop
        have hex0 : ∃ t : T, t ∉ Li i₀ := by
          by_contra hall; push Not at hall; exact hi₀ (eq_top_iff.mpr fun t _ ↦ hall t)
        obtain ⟨t₀, ht₀⟩ := hex0
        obtain ⟨⟨_, ⟨p, rfl⟩⟩, hp⟩ := hTransP.exists_smul_eq i₀ j
        have hp' : act p.1 i₀ = j := hp
        have hmap : (coordSubgroup e i₀).map (MulAut.conj p.1).toMonoidHom = coordSubgroup e j := by
          rw [hact p.1 i₀, hp']
        let x₀ : K := ⟨coordHom e i₀ t₀, coordSubgroup_le e i₀ ⟨t₀, rfl⟩⟩
        let y : K := ⟨p.1 * x₀.1 * p.1⁻¹, hKnorm.conj_mem x₀.1 x₀.2 p.1⟩
        refine ⟨e y j, fun hyj ↦ ht₀ ?_⟩
        have hy_mem : y.1 ∈ coordSubgroup e j := by
          rw [← hmap]; exact ⟨x₀.1, ⟨t₀, rfl⟩, rfl⟩
        have hyL : y.1 ∈ L := (hL_mem y).mpr fun r ↦ by
          by_cases hrj : r = j
          · subst hrj; exact hyj
          · rw [((mem_coordSubgroup_iff e j).mp hy_mem).2 r hrj]; exact (Li r).one_mem
        have hx₀L : x₀.1 ∈ L := by
          have h1 : x₀.1 = p.1⁻¹ * y.1 * p.1 := by dsimp [y]; group
          rw [h1]
          simpa only [Subgroup.coe_inv, inv_inv] using hP_norm_L p⁻¹ y.1 hyL
        have hmem0 := (hL_mem x₀).mp hx₀L i₀
        rwa [eval_coordHom_self] at hmem0
      let i0 : Fin k := ⟨0, by omega⟩
      let i1 : Fin k := ⟨1, by omega⟩
      have hi01 : i0 ≠ i1 := by simp [i0, i1]
      obtain ⟨t0, ht0⟩ := hall_prop i0
      obtain ⟨t1, ht1⟩ := hall_prop i1
      let x₁ : K := ⟨coordHom e i0 t0, coordSubgroup_le e i0 ⟨t0, rfl⟩⟩
      let x₂a : K := ⟨coordHom e i0 t0, coordSubgroup_le e i0 ⟨t0, rfl⟩⟩
      let x₂b : K := ⟨coordHom e i1 t1, coordSubgroup_le e i1 ⟨t1, rfl⟩⟩
      let x₂ : K := x₂a * x₂b
      have hx₂_eval : ∀ r : Fin k, e x₂ r = e x₂a r * e x₂b r := fun r ↦ by
        rw [map_mul, Pi.mul_apply]
      have hx₁_ne : x₁.1 • α ≠ α := fun hfix ↦ ht0 <| by
        have hx₁L := hKα_le_L x₁ hfix
        have hm := (hL_mem x₁).mp hx₁L i0
        rwa [eval_coordHom_self] at hm
      have hx₂_ne : x₂.1 • α ≠ α := fun hfix ↦ ht0 <| by
        have hx₂L := hKα_le_L x₂ hfix
        have hm := (hL_mem x₂).mp hx₂L i0
        rw [hx₂_eval, eval_coordHom_self, eval_coordHom_ne e hi01, mul_one] at hm
        exact hm
      obtain ⟨p, hp⟩ := h2_stab hx₁_ne hx₂_ne
      let c : K := ⟨p.1 * x₁.1 * p.1⁻¹, hKnorm.conj_mem x₁.1 x₁.2 p.1⟩
      have hdiff_P : (c⁻¹ * x₂).1 ∈ P := by
        have hpα : p.1 • α = α := p.2
        have hpinv : p.1⁻¹ • α = α := by
          calc p.1⁻¹ • α = p.1⁻¹ • (p.1 • α) := by rw [hpα]
            _ = α := inv_smul_smul p.1 α
        have hcα : c.1 • α = x₂.1 • α := by
          change (p.1 * x₁.1 * p.1⁻¹) • α = x₂.1 • α
          rw [mul_smul, mul_smul, hpinv, hp]
        change (c.1⁻¹ * x₂.1) • α = α
        rw [mul_smul, ← hcα, inv_smul_smul]
      have hdiff_L : (c⁻¹ * x₂).1 ∈ L := hKα_le_L (c⁻¹ * x₂) hdiff_P
      have hc_coord : c.1 ∈ coordSubgroup e (act p.1 i0) := by
        rw [← hact p.1 i0]; exact ⟨x₁.1, ⟨t0, rfl⟩, rfl⟩
      by_cases ha : act p.1 i0 = i0
      · have hc1 : e c i1 = 1 :=
          ((mem_coordSubgroup_iff e (act p.1 i0)).mp hc_coord).2 i1 (ha.symm ▸ hi01.symm)
        have hm := (hL_mem (c⁻¹ * x₂)).mp hdiff_L i1
        rw [map_mul, map_inv, Pi.mul_apply, Pi.inv_apply, hc1, inv_one, one_mul, hx₂_eval,
          eval_coordHom_ne e hi01.symm, eval_coordHom_self, one_mul] at hm
        exact ht1 hm
      · have hc0 : e c i0 = 1 :=
          ((mem_coordSubgroup_iff e (act p.1 i0)).mp hc_coord).2 i0 (Ne.symm ha)
        have hm := (hL_mem (c⁻¹ * x₂)).mp hdiff_L i0
        rw [map_mul, map_inv, Pi.mul_apply, Pi.inv_apply, hc0, inv_one, one_mul, hx₂_eval,
          eval_coordHom_self, eval_coordHom_ne e hi01, mul_one] at hm
        exact ht0 hm
    -- Case 3: all coordinate projections of H are surjective onto T
    · push Not at hprop
      have hsurjH : ∀ (i : Fin k) (t : T), ∃ h ∈ H, h i = t := fun i t ↦ by
        have ht : t ∈ H.map (Pi.evalMonoidHom (fun _ : Fin k ↦ T) i) :=
          hprop i ▸ Subgroup.mem_top t
        exact ht
      obtain ⟨S, rep, φ, hrep_self, hφ, hrep_iff, hbij⟩ := exists_diagReps_of_subdirect H hsurjH
      -- Every diagonal class has size ≥ 2 (else by transitivity of P, all have size 1, H = ⊤)
      have hdiag_P : ∀ (p : P) (i j : Fin k),
          DiagRel H i j → DiagRel H (act p.1 i) (act p.1 j) := fun p i j hij ↦ by
        by_contra hnot
        have hpair2 : ∀ a ∈ ({act p.1 i, act p.1 j} : Finset (Fin k)),
            ∀ b ∈ ({act p.1 i, act p.1 j} : Finset (Fin k)), DiagRel H a b → a = b := by
          intro a ha b hb hr
          simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
          rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
          · rfl
          · exact False.elim (hnot hr)
          · exact False.elim (hnot (diagRel_symm hr))
          · rfl
        have hne_act : act p.1 i ≠ act p.1 j := fun hEq ↦ hnot (hEq ▸ diagRel_refl H _)
        obtain ⟨t, ht⟩ := exists_ne (1 : T)
        obtain ⟨h', hh'H, hh'val⟩ := subdirect_surj_of_pairwise_not_diagRel H hsurjH
          {act p.1 i, act p.1 j} hpair2
          (fun s ↦ if s.1 = act p.1 i then 1 else t)
        let z' : K := e.symm h'
        have hz'P : z'.1 ∈ P := (hmemH z').mp (by simpa [z'] using hh'H)
        let z : K := ⟨p.1⁻¹ * z'.1 * p.1, by
          simpa only [inv_inv] using hKnorm.conj_mem z'.1 z'.2 p.1⁻¹⟩
        have hzP : z.1 ∈ P := by
          simpa only [Subgroup.coe_inv, inv_inv] using hconj_Kα p⁻¹ z' hz'P
        have hmap_i : (coordSubgroup e (act p.1 i)).map (MulAut.conj p.1⁻¹).toMonoidHom =
            coordSubgroup e i := by
          rw [hact p.1⁻¹ (act p.1 i)]; simp
        have hzi : e z i = 1 := by
          have hz'i : e z' (act p.1 i) = 1 := by
            have := hh'val ⟨act p.1 i, Finset.mem_insert_self _ _⟩
            simpa [z'] using this
          have := eval_conj_eq_one_of_eval_eq_one e hmap_i hz'i
          simpa only [inv_inv] using this
        have hzj : e z j = 1 := by
          obtain ⟨ψ, hψ⟩ := hij
          rw [hψ (e z) ((hmemH z).mpr hzP), hzi, map_one]
        have hz'j : e z' (act p.1 j) = 1 := by
          have hmap_j' : (coordSubgroup e j).map (MulAut.conj p.1).toMonoidHom =
              coordSubgroup e (act p.1 j) := hact p.1 j
          have h1 := eval_conj_eq_one_of_eval_eq_one e hmap_j' hzj
          have hz'_eq : (⟨p.1 * z.1 * p.1⁻¹, hKnorm.conj_mem z.1 z.2 p.1⟩ : K) = z' := by
            apply Subtype.ext; dsimp [z]; group
          rwa [hz'_eq] at h1
        have hz'j_t : e z' (act p.1 j) = t := by
          have := hh'val ⟨act p.1 j, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
          simpa [z', hne_act.symm] using this
        exact ht (hz'j_t.symm.trans hz'j)
      have hex_non_sing : ∃ i j : Fin k, i ≠ j ∧ DiagRel H i j := by
        by_contra hall
        push Not at hall
        have hpairAll : ∀ i ∈ (Finset.univ : Finset (Fin k)),
            ∀ j ∈ (Finset.univ : Finset (Fin k)), DiagRel H i j → i = j := fun i _ j _ hrel ↦ by
          by_contra hne; exact hall i j hne hrel
        apply hH_ne_top
        rw [eq_top_iff]
        intro f _
        obtain ⟨h, hhH, hhf⟩ := subdirect_surj_of_pairwise_not_diagRel H hsurjH
          Finset.univ hpairAll (fun s ↦ f s.1)
        have hEq : h = f := funext fun i ↦ hhf ⟨i, Finset.mem_univ i⟩
        exact hEq ▸ hhH
      have hall_nontriv : ∀ i : Fin k, ∃ j : Fin k, j ≠ i ∧ DiagRel H i j := fun i ↦ by
        obtain ⟨i₀, j₀, hij₀, hrel₀⟩ := hex_non_sing
        obtain ⟨⟨_, ⟨p, rfl⟩⟩, hp⟩ := hTransP.exists_smul_eq i₀ i
        refine ⟨act p.1 j₀, fun hEq ↦ hij₀ ?_, ?_⟩
        · have hpi : act p.1 i₀ = i := hp
          exact (act p.1).injective (hpi.trans hEq.symm)
        · have hpi : act p.1 i₀ = i := hp
          exact hpi ▸ hdiag_P p i₀ j₀ hrel₀
      by_cases hS2 : 2 ≤ S.card
      -- Subcase 3a: at least 2 diagonal classes (m ≥ 2)
      · obtain ⟨s₀, hs₀S, s₁, hs₁S, hs01⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
        obtain ⟨j₀, hj₀ne, hj₀rel⟩ := hall_nontriv s₀
        obtain ⟨j₁, hj₁ne, hj₁rel⟩ := hall_nontriv s₁
        have hrep01 : rep s₀ ≠ rep s₁ := fun hEq ↦ hs01 <| by
          have h1 := hrep_self ⟨s₀, hs₀S⟩
          have h2 := hrep_self ⟨s₁, hs₁S⟩
          have : (⟨s₀, hs₀S⟩ : S) = ⟨s₁, hs₁S⟩ := h1.symm.trans (hEq.trans h2)
          exact congrArg Subtype.val this
        have hrep_j0 : rep j₀ = rep s₀ := ((hrep_iff s₀ j₀).mp hj₀rel).symm
        have hrep_j1 : rep j₁ = rep s₁ := ((hrep_iff s₁ j₁).mp hj₁rel).symm
        obtain ⟨t, ht⟩ := exists_ne (1 : T)
        let x₁ : K := ⟨coordHom e s₀ t, coordSubgroup_le e s₀ ⟨t, rfl⟩⟩
        let x₂a : K := ⟨coordHom e s₀ t, coordSubgroup_le e s₀ ⟨t, rfl⟩⟩
        let x₂b : K := ⟨coordHom e s₁ t, coordSubgroup_le e s₁ ⟨t, rfl⟩⟩
        let x₂ : K := x₂a * x₂b
        have hx₂_eval : ∀ r : Fin k, e x₂ r = e x₂a r * e x₂b r := fun r ↦ by
          rw [map_mul, Pi.mul_apply]
        have hx₁_ne : x₁.1 • α ≠ α := fun hfix ↦ ht <| by
          have hrel := hφ j₀ (e x₁) ((hmemH x₁).mpr hfix)
          have hj0_val : e x₁ j₀ = 1 := eval_coordHom_ne e hj₀ne t
          have hs0_val : e x₁ (rep j₀).1 = t := by
            rw [hrep_j0, hrep_self ⟨s₀, hs₀S⟩]; exact eval_coordHom_self e s₀ t
          rw [hj0_val, hs0_val] at hrel
          exact (φ j₀).injective (hrel.symm.trans (map_one _).symm)
        have hx₂_ne : x₂.1 • α ≠ α := fun hfix ↦ ht <| by
          have hrel := hφ j₀ (e x₂) ((hmemH x₂).mpr hfix)
          have hj0_s1 : j₀ ≠ s₁ := fun hEq ↦ hrep01 (hrep_j0.symm.trans (congrArg rep hEq))
          have hj0_val : e x₂ j₀ = 1 := by
            rw [hx₂_eval, eval_coordHom_ne e hj₀ne, eval_coordHom_ne e hj0_s1, one_mul]
          have hs0_val : e x₂ (rep j₀).1 = t := by
            rw [hrep_j0, hrep_self ⟨s₀, hs₀S⟩, hx₂_eval, eval_coordHom_self,
              eval_coordHom_ne e hs01, mul_one]
          rw [hj0_val, hs0_val] at hrel
          exact (φ j₀).injective (hrel.symm.trans (map_one _).symm)
        obtain ⟨p, hp⟩ := h2_stab hx₁_ne hx₂_ne
        let c : K := ⟨p.1 * x₁.1 * p.1⁻¹, hKnorm.conj_mem x₁.1 x₁.2 p.1⟩
        have hdiff_H : e (c⁻¹ * x₂) ∈ H := (hmemH (c⁻¹ * x₂)).mpr <| by
          have hpα : p.1 • α = α := p.2
          have hpinv : p.1⁻¹ • α = α := by
            calc p.1⁻¹ • α = p.1⁻¹ • (p.1 • α) := by rw [hpα]
              _ = α := inv_smul_smul p.1 α
          have hcα : c.1 • α = x₂.1 • α := by
            change (p.1 * x₁.1 * p.1⁻¹) • α = x₂.1 • α
            rw [mul_smul, mul_smul, hpinv, hp]
          change (c.1⁻¹ * x₂.1) • α = α
          rw [mul_smul, ← hcα, inv_smul_smul]
        have hc_coord : c.1 ∈ coordSubgroup e (act p.1 s₀) := by
          rw [← hact p.1 s₀]; exact ⟨x₁.1, ⟨t, rfl⟩, rfl⟩
        -- act p s₀ cannot lie in BOTH class C₀ and class C₁
        by_cases hC0 : rep (act p.1 s₀) = rep s₀
        · have ha_ne_s1 : act p.1 s₀ ≠ s₁ := fun hEq ↦ hrep01 (hC0.symm.trans (congrArg rep hEq))
          have ha_ne_j1 : act p.1 s₀ ≠ j₁ := fun hEq ↦
            hrep01 (hC0.symm.trans ((congrArg rep hEq).trans hrep_j1))
          have hj1_s0 : j₁ ≠ s₀ := fun hEq ↦ hrep01 ((congrArg rep hEq).symm.trans hrep_j1)
          have hcs1 : e c s₁ = 1 :=
            ((mem_coordSubgroup_iff e (act p.1 s₀)).mp hc_coord).2 s₁ ha_ne_s1.symm
          have hcj1 : e c j₁ = 1 :=
            ((mem_coordSubgroup_iff e (act p.1 s₀)).mp hc_coord).2 j₁ ha_ne_j1.symm
          have hrel := hφ j₁ (e (c⁻¹ * x₂)) hdiff_H
          have hval_j1 : e (c⁻¹ * x₂) j₁ = 1 := by
            rw [map_mul, map_inv, Pi.mul_apply, Pi.inv_apply, hcj1, inv_one, one_mul,
              hx₂_eval, eval_coordHom_ne e hj1_s0, eval_coordHom_ne e hj₁ne, one_mul]
          have hval_s1 : e (c⁻¹ * x₂) (rep j₁).1 = t := by
            rw [hrep_j1, hrep_self ⟨s₁, hs₁S⟩, map_mul, map_inv, Pi.mul_apply, Pi.inv_apply,
              hcs1, inv_one, one_mul, hx₂_eval, eval_coordHom_ne e hs01.symm,
              eval_coordHom_self, one_mul]
          rw [hval_j1, hval_s1] at hrel
          exact ht ((φ j₁).injective (hrel.symm.trans (map_one _).symm))
        · have ha_ne_s0 : act p.1 s₀ ≠ s₀ := fun hEq ↦ hC0 (congrArg rep hEq)
          have ha_ne_j0 : act p.1 s₀ ≠ j₀ := fun hEq ↦
            hC0 ((congrArg rep hEq).trans hrep_j0)
          have hj0_s1 : j₀ ≠ s₁ := fun hEq ↦ hrep01 (hrep_j0.symm.trans (congrArg rep hEq))
          have hcs0 : e c s₀ = 1 :=
            ((mem_coordSubgroup_iff e (act p.1 s₀)).mp hc_coord).2 s₀ ha_ne_s0.symm
          have hcj0 : e c j₀ = 1 :=
            ((mem_coordSubgroup_iff e (act p.1 s₀)).mp hc_coord).2 j₀ ha_ne_j0.symm
          have hrel := hφ j₀ (e (c⁻¹ * x₂)) hdiff_H
          have hval_j0 : e (c⁻¹ * x₂) j₀ = 1 := by
            rw [map_mul, map_inv, Pi.mul_apply, Pi.inv_apply, hcj0, inv_one, one_mul,
              hx₂_eval, eval_coordHom_ne e hj₀ne, eval_coordHom_ne e hj0_s1, one_mul]
          have hval_s0 : e (c⁻¹ * x₂) (rep j₀).1 = t := by
            rw [hrep_j0, hrep_self ⟨s₀, hs₀S⟩, map_mul, map_inv, Pi.mul_apply, Pi.inv_apply,
              hcs0, inv_one, one_mul, hx₂_eval, eval_coordHom_self,
              eval_coordHom_ne e hs01, mul_one]
          rw [hval_j0, hval_s0] at hrel
          exact ht ((φ j₀).injective (hrel.symm.trans (map_one _).symm))
      -- Subcase 3b: S.card = 1 (full diagonal subgroup H ≃* T)
      · have hS_pos : 0 < S.card :=
          Finset.card_pos.mpr ⟨(rep ⟨0, by omega⟩).1, (rep ⟨0, by omega⟩).2⟩
        have hS1 : S.card = 1 := by omega
        obtain ⟨s₀, hs₀_eq⟩ := Finset.card_eq_one.mp hS1
        have hrep_all : ∀ i : Fin k, (rep i).1 = s₀ := fun i ↦ by
          have hm : (rep i).1 ∈ ({s₀} : Finset (Fin k)) := hs₀_eq ▸ (rep i).2
          exact Finset.mem_singleton.mp hm
        have hφ_all : ∀ (i : Fin k) (h : Fin k → T), h ∈ H → h i = φ i (h s₀) := fun i h hh ↦ by
          rw [← hrep_all i]; exact hφ i h hh
        have hcard_H : Nat.card H = Nat.card T := by
          have h1 : Nat.card H = Nat.card (S → T) := Nat.card_congr (Equiv.ofBijective _ hbij)
          have hScard : Nat.card ↥S = 1 := by rw [Nat.card_eq_fintype_card, Fintype.card_coe, hS1]
          rw [h1, Nat.card_fun, hScard, pow_one]
        have hcard_Kα : Nat.card Kα = Nat.card T := by
          have heq : Nat.card Kα = Nat.card H :=
            Nat.card_congr (Kα.equivMapOfInjective e.toMonoidHom e.injective).toEquiv
          exact heq.trans hcard_H
        have hcard_Δ : Nat.card Δ = Nat.card T ^ (k - 1) := by
          have h_orb : Nat.card Δ = Kα.index := by
            let orbFun : K ⧸ Kα → Δ := Quotient.lift (fun x : K ↦ x.1 • α) fun x y hxy ↦ by
              have hm : (x⁻¹ * y).1 • α = α := QuotientGroup.leftRel_apply.mp hxy
              have hm' : (x.1⁻¹ * y.1) • α = α := hm
              calc x.1 • α = x.1 • ((x.1⁻¹ * y.1) • α) := by rw [hm']
                _ = y.1 • α := by rw [← mul_smul, mul_inv_cancel_left]
            have hbi : Function.Bijective orbFun := by
              refine ⟨fun q₁ q₂ hEq ↦ ?_, fun δ ↦ ?_⟩
              · induction q₁ using QuotientGroup.induction_on with
                | H x =>
                  induction q₂ using QuotientGroup.induction_on with
                  | H y =>
                    apply QuotientGroup.eq.mpr
                    change (x.1⁻¹ * y.1) • α = α
                    have hxy : x.1 • α = y.1 • α := hEq
                    rw [mul_smul, ← hxy, inv_smul_smul]
              · obtain ⟨x, hx⟩ := hKtrans.exists_smul_eq α δ
                exact ⟨QuotientGroup.mk x, hx⟩
            exact (Nat.card_congr (Equiv.ofBijective orbFun hbi)).symm
          have hlag := Subgroup.card_mul_index Kα
          have hcardK : Nat.card K = Nat.card T ^ k := by
            rw [Nat.card_congr e.toEquiv, Nat.card_fun, Nat.card_fin]
          rw [hcard_Kα, ← h_orb, hcardK] at hlag
          have hk1 : k = 1 + (k - 1) := by omega
          rw [hk1, pow_add, pow_one] at hlag
          exact Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α := T)) hlag
        by_cases hk2 : k = 2
        -- Subsubcase 3b(i): k = 2 (T_0 is regular on Δ, P preserves element orders on T_0 \ {1})
        · let i0 : Fin k := ⟨0, by omega⟩
          let i1 : Fin k := ⟨1, by omega⟩
          have hi01 : i0 ≠ i1 := by simp [i0, i1]
          have hfin2 : ∀ i : Fin k, i = i0 ∨ i = i1 := fun i ↦ by
            have := i.2; omega
          have hdiag01 : DiagRel H i0 i1 :=
            (hrep_iff i0 i1).mpr (Subtype.ext ((hrep_all i0).trans (hrep_all i1).symm))
          obtain ⟨ψ01, hψ01⟩ := hdiag01
          have hT0_inj : Function.Injective (fun t : T ↦ coordHom e i0 t • α) := fun t₁ t₂ hEq ↦ by
            let x : K := ⟨coordHom e i0 (t₁⁻¹ * t₂), coordSubgroup_le e i0 ⟨_, rfl⟩⟩
            have hxP : x.1 ∈ P := by
              change coordHom e i0 (t₁⁻¹ * t₂) • α = α
              have hEq' : coordHom e i0 t₁ • α = coordHom e i0 t₂ • α := hEq
              rw [map_mul, map_inv, mul_smul, ← hEq', inv_smul_smul]
            have hxH : e x ∈ H := (hmemH x).mpr hxP
            have h1 := hψ01 (e x) hxH
            rw [eval_coordHom_ne e hi01.symm, eval_coordHom_self] at h1
            exact inv_mul_eq_one.mp (ψ01.injective (h1.symm.trans (map_one _).symm))
          obtain ⟨a, b, ha1, hb1, hab⟩ := exists_two_ne_orderOf_of_isNonabelianSimple (T := T)
          have ha_ne : coordHom e i0 a • α ≠ α := fun hEq ↦ ha1 <|
            hT0_inj (show coordHom e i0 a • α = coordHom e i0 1 • α by
              rw [map_one, one_smul]; exact hEq)
          have hb_ne : coordHom e i0 b • α ≠ α := fun hEq ↦ hb1 <|
            hT0_inj (show coordHom e i0 b • α = coordHom e i0 1 • α by
              rw [map_one, one_smul]; exact hEq)
          obtain ⟨p, hp⟩ := h2_stab ha_ne hb_ne
          let xa : K := ⟨coordHom e i0 a, coordSubgroup_le e i0 ⟨a, rfl⟩⟩
          let c : K := ⟨p.1 * xa.1 * p.1⁻¹, hKnorm.conj_mem xa.1 xa.2 p.1⟩
          have hc_ord : orderOf c.1 = orderOf a := by
            have h1 : orderOf c.1 = orderOf xa.1 := (MulAut.conj p.1).orderOf_eq xa.1
            have h2 : orderOf xa.1 = orderOf a :=
              orderOf_injective (coordHom e i0) (coordHom_injective e i0) a
            exact h1.trans h2
          have hcα : c.1 • α = coordHom e i0 b • α := by
            have hpα : p.1 • α = α := p.2
            have hpinv : p.1⁻¹ • α = α := by
              calc p.1⁻¹ • α = p.1⁻¹ • (p.1 • α) := by rw [hpα]
                _ = α := inv_smul_smul p.1 α
            change (p.1 * xa.1 * p.1⁻¹) • α = coordHom e i0 b • α
            rw [mul_smul, mul_smul, hpinv, hp]
          have hc_coord : c.1 ∈ coordSubgroup e (act p.1 i0) := by
            rw [← hact p.1 i0]; exact ⟨xa.1, ⟨a, rfl⟩, rfl⟩
          rcases hfin2 (act p.1 i0) with h0 | h1
          · rw [h0] at hc_coord
            obtain ⟨t, ht⟩ := hc_coord
            have htb : t = b := hT0_inj (show coordHom e i0 t • α = coordHom e i0 b • α by
              rw [ht]; exact hcα)
            have hord_t : orderOf c.1 = orderOf b := by
              rw [← ht, htb]
              exact orderOf_injective (coordHom e i0) (coordHom_injective e i0) b
            exact hab (hc_ord.symm.trans hord_t)
          · rw [h1] at hc_coord
            obtain ⟨s, hs⟩ := hc_coord
            have hord_s : orderOf s = orderOf a := by
              have hord_c : orderOf c.1 = orderOf s := by
                rw [← hs]; exact orderOf_injective (coordHom e i1) (coordHom_injective e i1) s
              exact hord_c.symm.trans hc_ord
            obtain ⟨h, hhH, hh1⟩ := hsurjH i1 s⁻¹
            let z : K := e.symm h
            have hzP : z.1 ∈ P := (hmemH z).mp (by simpa [z] using hhH)
            have hzα : z.1 • α = α := hzP
            have hc1 : e c i1 = s := by
              have hceq : c = ⟨coordHom e i1 s, coordSubgroup_le e i1 ⟨s, rfl⟩⟩ :=
                Subtype.ext hs.symm
              rw [hceq, eval_coordHom_self]
            have hcz_coord : (c * z).1 ∈ coordSubgroup e i0 :=
              (mem_coordSubgroup_iff e i0).mpr ⟨(c * z).2, fun j hj ↦ by
                have hj1 : j = i1 := (hfin2 j).resolve_left hj
                subst hj1
                have hzi1 : e z i1 = s⁻¹ := by
                  dsimp only [z]; rw [e.apply_symm_apply]; exact hh1
                rw [map_mul, Pi.mul_apply, hc1, hzi1, mul_inv_cancel]⟩
            obtain ⟨t, ht⟩ := hcz_coord
            have htb : t = b := hT0_inj <| by
              change coordHom e i0 t • α = coordHom e i0 b • α
              rw [ht, Subgroup.coe_mul, mul_smul, hzα, hcα]
            have ht_eq : t = ψ01.symm s⁻¹ := by
              have hcz0 : e (c * z) i0 = t := by
                have hceq : c * z = ⟨coordHom e i0 t, coordSubgroup_le e i0 ⟨t, rfl⟩⟩ :=
                  Subtype.ext ht.symm
                rw [hceq, eval_coordHom_self]
              have hc0 : e c i0 = 1 := by
                have hceq : c = ⟨coordHom e i1 s, coordSubgroup_le e i1 ⟨s, rfl⟩⟩ :=
                  Subtype.ext hs.symm
                rw [hceq, eval_coordHom_ne e hi01]
              have hz0 : h i0 = t := by
                have := hcz0
                rw [map_mul, Pi.mul_apply, hc0, one_mul] at this
                dsimp only [z] at this
                rwa [e.apply_symm_apply] at this
              have hrel := hψ01 h hhH
              rw [hh1, hz0] at hrel
              exact (ψ01.symm_apply_eq.mpr hrel).symm
            have hord_b : orderOf b = orderOf s := by
              rw [← htb, ht_eq, MulEquiv.orderOf_eq, orderOf_inv]
            exact hab (hord_s.symm.trans hord_b.symm)
        -- Subsubcase 3b(ii): k ≥ 3 (cardinality bound on union of T_i-orbits)
        · have hk3 : 3 ≤ k := by omega
          let U : Set Δ := {δ : Δ | ∃ (i : Fin k) (t : T), t ≠ 1 ∧ coordHom e i t • α = δ}
          have hU_sub : ∀ δ ∈ U, δ ≠ α := by
            rintro δ ⟨i, t, ht1, rfl⟩ hfix
            let x : K := ⟨coordHom e i t, coordSubgroup_le e i ⟨t, rfl⟩⟩
            have hxH : e x ∈ H := (hmemH x).mpr hfix
            obtain ⟨j, hjne, _⟩ := hall_nontriv i
            have h1 := hφ_all j (e x) hxH
            have h2 := hφ_all i (e x) hxH
            rw [eval_coordHom_ne e hjne] at h1
            rw [eval_coordHom_self] at h2
            have hs0_one : e x s₀ = 1 := (φ j).injective (h1.symm.trans (map_one _).symm)
            rw [hs0_one, map_one] at h2
            exact ht1 h2
          have hU_inv : ∀ (p : P) (δ : Δ), δ ∈ U → p.1 • δ ∈ U := by
            rintro p _ ⟨i, t, ht1, rfl⟩
            let x : K := ⟨coordHom e i t, coordSubgroup_le e i ⟨t, rfl⟩⟩
            let y : K := ⟨p.1 * x.1 * p.1⁻¹, hKnorm.conj_mem x.1 x.2 p.1⟩
            have hy_mem : y.1 ∈ coordSubgroup e (act p.1 i) := by
              rw [← hact p.1 i]; exact ⟨x.1, ⟨t, rfl⟩, rfl⟩
            obtain ⟨s, hs⟩ := hy_mem
            have hs1 : s ≠ 1 := fun h1 ↦ ht1 <| by
              rw [h1, map_one] at hs
              have hx1 : x.1 = 1 := by
                calc x.1 = p.1⁻¹ * y.1 * p.1 := by dsimp [y]; group
                  _ = 1 := by rw [← hs]; group
              exact coordHom_injective e i (hx1.trans (map_one _).symm)
            refine ⟨act p.1 i, s, hs1, ?_⟩
            have hpα : p.1 • α = α := p.2
            have hpinv : p.1⁻¹ • α = α := by
              calc p.1⁻¹ • α = p.1⁻¹ • (p.1 • α) := by rw [hpα]
                _ = α := inv_smul_smul p.1 α
            rw [hs]
            change (p.1 * x.1 * p.1⁻¹) • α = p.1 • (x.1 • α)
            rw [mul_smul, mul_smul, hpinv]
          have hU_eq : U = {δ : Δ | δ ≠ α} := Set.ext fun δ ↦ ⟨hU_sub δ, fun hδα ↦ by
            obtain ⟨t, ht⟩ := exists_ne (1 : T)
            let i₀ : Fin k := ⟨0, by omega⟩
            have hmem0 : coordHom e i₀ t • α ∈ U := ⟨i₀, t, ht, rfl⟩
            have hne0 : coordHom e i₀ t • α ≠ α := hU_sub _ hmem0
            obtain ⟨p, hp⟩ := h2_stab hne0 hδα
            exact hp ▸ hU_inv p _ hmem0⟩
          have hU_card_le : Nat.card U ≤ k * (Nat.card T - 1) := by
            let f : (Fin k × {t : T // t ≠ 1}) → U :=
              fun ⟨i, t⟩ ↦ ⟨coordHom e i t.1 • α, i, t.1, t.2, rfl⟩
            have hf_surj : Function.Surjective f := by
              rintro ⟨δ, i, t, ht, rfl⟩; exact ⟨⟨i, ⟨t, ht⟩⟩, rfl⟩
            have h1 := Nat.card_le_card_of_surjective f hf_surj
            have hTsub : Nat.card {t : T // t ≠ 1} = Nat.card T - 1 := by
              let _ : Fintype T := Fintype.ofFinite T
              let _ : DecidableEq T := Classical.decEq T
              have _ : Unique {x : T // x = 1} := ⟨⟨⟨1, rfl⟩⟩, fun ⟨_, h⟩ ↦ Subtype.ext h⟩
              rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
                Fintype.card_subtype_compl (fun x : T ↦ x = 1),
                Fintype.card_unique (α := {x : T // x = 1})]
            rw [Nat.card_prod, Nat.card_fin, hTsub] at h1
            exact h1
          have hU_card_eq : Nat.card U = Nat.card Δ - 1 := by
            rw [hU_eq]
            let _ : Fintype Δ := Fintype.ofFinite Δ
            let _ : DecidableEq Δ := Classical.decEq Δ
            have _ : Unique {x : Δ // x = α} := ⟨⟨⟨α, rfl⟩⟩, fun ⟨_, h⟩ ↦ Subtype.ext h⟩
            rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
            have h1 := Fintype.card_subtype_compl (fun δ : Δ ↦ δ = α)
            rw [Fintype.card_unique (α := {x : Δ // x = α})] at h1
            exact h1
          have hlt := mul_pred_lt_pow_pred hk3 (three_le_natCard_of_isNonabelianSimple (T := T))
          rw [hU_card_eq, hcard_Δ] at hU_card_le
          omega

end BurnsideTwoTransitiveSocle

end PraegerSocle
