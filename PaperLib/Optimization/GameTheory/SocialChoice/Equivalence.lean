module

public import PaperLib.Optimization.GameTheory.SocialChoice.Basic

/-!
# The Muller–Satterthwaite Equivalence

This module establishes the Muller–Satterthwaite equivalence for social choice functions
`f : Profile A N → A` over any finite nonempty alternative type `A` and any number of voters
`N : ℕ`:

`(IsMonotonic f ∧ IsUnanimous f) ↔ (Function.Surjective f ∧ IsStrategyProof f)`

Specifically:
1. `PaperLib.SocialChoice.IsMonotonic.isStrategyProof`: every Maskin monotonic social choice
   function is strategy-proof (via top-promotion of the manipulated outcome).
2. `PaperLib.SocialChoice.IsUnanimous.surjective`: every unanimous social choice function on a
   finite nonempty alternative type is surjective (via constant top-promoted profiles).
3. `PaperLib.SocialChoice.IsStrategyProof.isMonotonic`: every strategy-proof social choice
   function is Maskin monotonic (proved by induction on `k ≤ N`, updating coordinates
   `0, ..., k - 1` one by one via `Function.update`).
4. `PaperLib.SocialChoice.isUnanimous_of_isMonotonic_of_surjective`: every Maskin monotonic and
   surjective social choice function is unanimous.
5. `PaperLib.SocialChoice.isMonotonic_and_isUnanimous_iff_surjective_and_isStrategyProof`: the
   full bidirectional equivalence, together with concrete `Fin 3` applications showing that the
   `3`-voter plurality tie-break rule `PaperLib.SocialChoice.pluralityFinThree` fails Maskin
   monotonicity.

## Main declarations

- `PaperLib.SocialChoice.IsMonotonic.isStrategyProof`
- `PaperLib.SocialChoice.IsUnanimous.surjective`
- `PaperLib.SocialChoice.IsStrategyProof.isMonotonic`
- `PaperLib.SocialChoice.isUnanimous_of_isMonotonic_of_surjective`
- `PaperLib.SocialChoice.isMonotonic_and_isUnanimous_iff_surjective_and_isStrategyProof`
- `PaperLib.SocialChoice.not_isMonotonic_pluralityFinThree`

## References

- S. Barberà, *The Manipulation of Social Choice Mechanisms that Do Not Leave "Too Much" to
  Chance*, Econometrica (1977), doi:10.2307/1913950.
- S. Koray, *Self-Selective Social Choice Functions Verify Arrow and Gibbard-Satterthwaite
  Theorems*, Econometrica (2000), doi:10.1111/1468-0262.00143.
- C. F. Manski, *Social Choice with Partial Knowledge of Treatment Response*, Princeton University
  Press, 2006, doi:10.1515/9780691217734.
- E. Muller and M. A. Satterthwaite, *The Equivalence of Strong Positive Association and
  Strategy-Proofness*, Journal of Economic Theory (1977), Zbl 0402.90004.
-/

public section

namespace PaperLib.SocialChoice

/-! ### Forward Implications -/

section Forward

/-- Every Maskin monotonic social choice function `f : Profile A N → A` is strategy-proof. -/
theorem IsMonotonic.isStrategyProof {A : Type*} {N : ℕ} {f : Profile A N → A}
    (hf : IsMonotonic f) : IsStrategyProof f := by
  rw [isMonotonic_iff] at hf
  rw [isStrategyProof_iff]
  intro i p q
  by_contra hnot
  push Not at hnot
  obtain ⟨hrel, hne⟩ := hnot
  let p' : Profile A N := Function.update p i q
  let a : A := f p
  let c : A := f p'
  have hca : (p i).rel c a := by
    rcases (p i).trichotomous a c with h | h | h
    · exact absurd h hrel
    · exact absurd h hne
    · exact h
  let p'' : Profile A N := Function.update p i ((p i).moveToTop c)
  have hfp''₁ : f p'' = a := by
    refine hf p p'' a rfl fun j b hjb ↦ ?_
    by_cases hji : j = i
    · subst hji
      dsimp only [p'']
      rw [Function.update_self]
      have hbc : b ≠ c := fun h ↦ (p j).asymm hca (h ▸ hjb)
      exact (p j).rel_moveToTop_of_rel c a b hjb hbc
    · dsimp only [p'']
      rw [Function.update_of_ne hji]
      exact hjb
  have hfp''₂ : f p'' = c := by
    have hp''_upd : p'' = Function.update p' i ((p i).moveToTop c) := by
      funext j
      by_cases hji : j = i
      · subst hji
        simp [p'', p']
      · simp [p'', p', hji]
    rw [hp''_upd]
    refine hf p' (Function.update p' i ((p i).moveToTop c)) c rfl fun j b hjb ↦ ?_
    by_cases hji : j = i
    · subst hji
      rw [Function.update_self, LinearPreference.moveToTop_rel_iff]
      exact Or.inl ⟨rfl, (p' j).ne_of_rel hjb |>.symm⟩
    · rw [Function.update_of_ne hji]
      exact hjb
  exact hne (hfp''₁.symm.trans hfp''₂)

/-- Every unanimous social choice function `f : Profile A N → A` over a finite nonempty
alternative type is surjective. -/
theorem IsUnanimous.surjective {A : Type*} [Finite A] [Nonempty A] {N : ℕ}
    {f : Profile A N → A} (hf : IsUnanimous f) : Function.Surjective f := by
  rw [isUnanimous_iff] at hf
  obtain ⟨P₀⟩ := LinearPreference.exists_linearPreference A
  intro a
  exact ⟨fun _ ↦ P₀.moveToTop a, hf (fun _ ↦ P₀.moveToTop a) a fun _ ↦ P₀.top_moveToTop a⟩

end Forward

/-! ### Reverse Implications and the Muller–Satterthwaite Equivalence -/

section Reverse

private def hybridProfile {A : Type*} {N : ℕ} (p p' : Profile A N) (k : ℕ) : Profile A N :=
  fun i ↦ if i.1 < k then p' i else p i

private theorem hybridProfile_zero {A : Type*} {N : ℕ} (p p' : Profile A N) :
    hybridProfile p p' 0 = p := by
  funext i
  simp [hybridProfile]

private theorem hybridProfile_of_le {A : Type*} {N : ℕ} (p p' : Profile A N) {k : ℕ}
    (hk : N ≤ k) : hybridProfile p p' k = p' := by
  funext i
  simp [hybridProfile, Nat.lt_of_lt_of_le i.isLt hk]

private theorem hybridProfile_succ {A : Type*} {N : ℕ} (p p' : Profile A N) {k : ℕ}
    (hk : k < N) :
    hybridProfile p p' (k + 1) =
      Function.update (hybridProfile p p' k) ⟨k, hk⟩ (p' ⟨k, hk⟩) := by
  funext i
  by_cases hi : i = ⟨k, hk⟩
  · subst hi
    simp [hybridProfile]
  · have hne : i.1 ≠ k := fun h ↦ hi (Fin.ext h)
    rw [Function.update_of_ne hi]
    simp only [hybridProfile, Nat.lt_succ_iff_lt_or_eq, hne, or_false]

private theorem update_hybridProfile_succ {A : Type*} {N : ℕ} (p p' : Profile A N) {k : ℕ}
    (hk : k < N) :
    Function.update (hybridProfile p p' (k + 1)) ⟨k, hk⟩ (p ⟨k, hk⟩) =
      hybridProfile p p' k := by
  funext i
  by_cases hi : i = ⟨k, hk⟩
  · subst hi
    simp [hybridProfile]
  · have hne : i.1 ≠ k := fun h ↦ hi (Fin.ext h)
    rw [Function.update_of_ne hi]
    simp only [hybridProfile, Nat.lt_succ_iff_lt_or_eq, hne, or_false]

/-- Every strategy-proof social choice function `f : Profile A N → A` is Maskin monotonic
(proved by induction on `k ≤ N` updating coordinates `0, ..., k - 1` one by one via
`Function.update`). -/
theorem IsStrategyProof.isMonotonic {A : Type*} {N : ℕ} {f : Profile A N → A}
    (hsp : IsStrategyProof f) : IsMonotonic f := by
  rw [isStrategyProof_iff] at hsp
  rw [isMonotonic_iff]
  intro p p' a hfp hrel
  have hprefix : ∀ k ≤ N, f (hybridProfile p p' k) = a := by
    intro k
    induction k with
    | zero =>
      intro _
      rw [hybridProfile_zero]
      exact hfp
    | succ k ih =>
      intro hkN
      have hk : k < N := hkN
      have ihk : f (hybridProfile p p' k) = a := ih (Nat.le_of_succ_le hkN)
      let i₀ : Fin N := ⟨k, hk⟩
      let q₀ : Profile A N := hybridProfile p p' k
      let q₁ : Profile A N := hybridProfile p p' (k + 1)
      have hq₁_eq : q₁ = Function.update q₀ i₀ (p' i₀) := hybridProfile_succ p p' hk
      have hq₀_eq : q₀ = Function.update q₁ i₀ (p i₀) :=
        (update_hybridProfile_succ p p' hk).symm
      have hq₀_i₀ : q₀ i₀ = p i₀ := by simp [q₀, i₀, hybridProfile]
      have hq₁_i₀ : q₁ i₀ = p' i₀ := by simp [q₁, i₀, hybridProfile]
      have h1 : (p i₀).rel a (f q₁) ∨ a = f q₁ := by
        have h := hsp i₀ q₀ (p' i₀)
        rwa [hq₀_i₀, ihk, ← hq₁_eq] at h
      have h2 : (p' i₀).rel (f q₁) a ∨ f q₁ = a := by
        have h := hsp i₀ q₁ (p i₀)
        rwa [hq₁_i₀, ← hq₀_eq, ihk] at h
      rcases h1 with hac | rfl
      · rcases h2 with hca | rfl
        · exact absurd hca ((p' i₀).asymm (hrel i₀ (f q₁) hac))
        · rfl
      · rfl
  have hN := hprefix N le_rfl
  rwa [hybridProfile_of_le p p' le_rfl] at hN

/-- Every social choice function `f : Profile A N → A` over a finite nonempty alternative type
that is both Maskin monotonic and surjective is unanimous. -/
theorem isUnanimous_of_isMonotonic_of_surjective {A : Type*} [Finite A] [Nonempty A] {N : ℕ}
    {f : Profile A N → A} (hmono : IsMonotonic f) (hsurj : Function.Surjective f) :
    IsUnanimous f := by
  rw [isMonotonic_iff] at hmono
  rw [isUnanimous_iff]
  intro p a htop
  obtain ⟨q, hq⟩ := hsurj a
  refine hmono q p a hq fun i b hab ↦ ?_
  have hne : b ≠ (p i).top := by
    rw [htop i]
    exact (q i).ne_of_rel hab |>.symm
  rw [← htop i]
  exact (p i).top_rel_of_ne hne

/-- **Muller–Satterthwaite equivalence**: a social choice function `f : Profile A N → A` over a
finite nonempty alternative type is Maskin monotonic and unanimous if and only if it is surjective
and strategy-proof. -/
theorem isMonotonic_and_isUnanimous_iff_surjective_and_isStrategyProof
    {A : Type*} [Finite A] [Nonempty A] {N : ℕ} (f : Profile A N → A) :
    (IsMonotonic f ∧ IsUnanimous f) ↔ (Function.Surjective f ∧ IsStrategyProof f) :=
  ⟨fun ⟨hmono, hunan⟩ ↦ ⟨hunan.surjective, hmono.isStrategyProof⟩,
    fun ⟨hsurj, hsp⟩ ↦
      ⟨hsp.isMonotonic, isUnanimous_of_isMonotonic_of_surjective hsp.isMonotonic hsurj⟩⟩

/-- Concrete witness corollary: `PaperLib.SocialChoice.pluralityFinThree` fails Maskin
monotonicity because it fails strategy-proofness. -/
theorem not_isMonotonic_pluralityFinThree : ¬ IsMonotonic pluralityFinThree :=
  fun hmono ↦ not_isStrategyProof_pluralityFinThree hmono.isStrategyProof

end Reverse

end PaperLib.SocialChoice
