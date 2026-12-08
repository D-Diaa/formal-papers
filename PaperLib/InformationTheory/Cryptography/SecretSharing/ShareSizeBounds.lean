module

public import PaperLib.InformationTheory.Entropy.PolymatroidCone.ZhangYeung
public import CslibFrontier.Crypto.Protocols.SecretSharing.AccessStructure.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Share-Size Lower Bounds for Secret Sharing via Polymatroids

Secret-sharing polymatroids on `Option Party` (`none` is the secret, `some i` is party `i`), the
entropic bridge from perfect `AccessScheme`s, the Capocelli–De Santis–Gargano–Vaccaro `3 / 2`
lower bound for the path `P₄`, Csirmaz's `Ω(n / log n)` lower bound, and non-vacuity witnesses.

## Main definitions

- `IsSecretSharingPolymatroid`: a polymatroid rank function `f` on `Finset (Option Party)` with
  `f {none} = 1`, `f (X ∪ {none}) = f X` for authorized `X`, and `f (X ∪ {none}) = f X + 1` for
  unauthorized `X`.
- `SchemeCoord`, `schemeJointLaw`, `schemeRank`: the joint secret/share law of an `AccessScheme`
  and its joint-entropy profile normalized by the entropy of the secret.
- `p4Access`: the access structure of the path `P₄` on `Fin 4`; `p4WitnessScheme`: an explicit
  perfect scheme for it over `ZMod 2`; `cnfScheme`: the CNF (Ito–Saito–Nishizeki) scheme.
- `CsirmazParty`, `csirmazAccess`: Csirmaz-type access structure on `k + 2 ^ k - 2` parties.

## Main results

- `IsSecretSharingPolymatroid.one_le_sub_of_authorized`,
  `IsSecretSharingPolymatroid.insert_sub_le_insert_sub_sub_one`: the basic independence lemmas.
- `isSecretSharingPolymatroid_of_accessScheme`: `schemeRank` is a secret-sharing polymatroid,
  its rescaling is entropic, and `schemeRank … {some i} ≤ log |Share i| / H(μ)`;
  `card_rpow_le_card_share` converts normalized bounds into share-cardinality bounds.
- `capocelli_p4_polymatroid_bound`, `capocelli_p4_accessScheme_bound`: `3 ≤ f {1} + f {2}` and
  `|Secret| ^ (3 / 2) ≤ max |Share 1| |Share 2|` for `P₄`, sharp by
  `exists_p4_isSecretSharingPolymatroid_sharp`.
- `csirmaz_polymatroid_sum_bound`, `csirmaz_polymatroid_max_bound`,
  `csirmaz_polymatroid_log_bound`, `csirmaz_accessScheme_bound`: `2 ^ k - 2` lower bound on the
  joint share of the main parties and the resulting `Ω(N / log N)` share bound.
- `cnfScheme`, `exists_isSecretSharingPolymatroid_isEntropicRank`, `csirmaz_four_witness`: the CNF
  scheme realizes every access structure with unauthorized empty coalition, so it has an entropic
  secret-sharing polymatroid.

## References

- R. M. Capocelli, A. De Santis, L. Gargano, and U. Vaccaro, *On the size of shares for secret
  sharing schemes*, J. Cryptology 6 (1993), 157–167, DOI: `10.1007/BF00198463`.
- L. Csirmaz, *The size of a share must be large*, J. Cryptology 10 (1997), 223–231,
  DOI: `10.1007/s001459900029`.
- M. Ito, A. Saito, and T. Nishizeki, *Secret sharing scheme realizing general access structure*,
  Electronics and Communications in Japan, Part III 72 (1989), 56–64,
  DOI: `10.1002/ecjc.4430720906`.
-/

namespace PaperLib.InformationTheory.Cryptography.SecretSharing.ShareSizeBounds

public section

noncomputable section

open scoped BigOperators
open Cslib.Crypto.Protocols.SecretSharing _root_.InformationTheory

/-! ### Secret-sharing polymatroids -/

section Polymatroid

variable {Party : Type*} [DecidableEq Party]

/-- A *secret-sharing polymatroid* for an access structure `A` on `Party` is a polymatroid rank
function `f` on `Finset (Option Party)` (`none` is the secret, `some i` is party `i`) normalized by
`f {none} = 1`, such that adding the secret to an authorized coalition does not increase the rank,
while adding it to an unauthorized coalition increases the rank by exactly `1`. -/
@[expose] def IsSecretSharingPolymatroid (A : AccessStructure Party)
    (f : Finset (Option Party) → ℝ) : Prop :=
  IsPolymatroidRank f ∧ f {none} = 1 ∧
    (∀ X : Finset Party, A.authorized X → f (insert none (X.image some)) = f (X.image some)) ∧
    (∀ X : Finset Party, ¬ A.authorized X →
      f (insert none (X.image some)) = f (X.image some) + 1)

namespace IsSecretSharingPolymatroid

variable {A : AccessStructure Party} {f : Finset (Option Party) → ℝ}

/-- A secret-sharing polymatroid is a polymatroid rank function. -/
theorem isPolymatroidRank (hf : IsSecretSharingPolymatroid A f) : IsPolymatroidRank f := hf.1

/-- The secret has normalized rank `1`. -/
theorem map_secret (hf : IsSecretSharingPolymatroid A f) : f {none} = 1 := hf.2.1

/-- Authorized coalitions determine the secret. -/
theorem map_insert_none_of_authorized (hf : IsSecretSharingPolymatroid A f) {X : Finset Party}
    (hX : A.authorized X) : f (insert none (X.image some)) = f (X.image some) := hf.2.2.1 X hX

/-- Unauthorized coalitions learn nothing about the secret. -/
theorem map_insert_none_of_not_authorized (hf : IsSecretSharingPolymatroid A f)
    {X : Finset Party} (hX : ¬ A.authorized X) :
    f (insert none (X.image some)) = f (X.image some) + 1 := hf.2.2.2 X hX

/-- **Basic share-size lemma**: if `X ⊆ Y`, `X` is unauthorized, and `Y` is authorized, then the
rank increases by at least `1` from `X` to `Y`. -/
theorem one_le_sub_of_authorized (hf : IsSecretSharingPolymatroid A f) {X Y : Finset Party}
    (hXY : X ⊆ Y) (hX : ¬ A.authorized X) (hY : A.authorized Y) :
    1 ≤ f (Y.image some) - f (X.image some) := by
  have hmono := hf.isPolymatroidRank.mono
    (Finset.insert_subset_insert none (Finset.image_subset_image (f := some) hXY))
  have h1 := hf.map_insert_none_of_authorized hY
  have h2 := hf.map_insert_none_of_not_authorized hX
  linarith

/-- Marginal diminishing returns on party coalitions. -/
theorem insert_sub_le_insert_sub (hf : IsSecretSharingPolymatroid A f) {S T : Finset Party}
    (hST : S ⊆ T) (i : Party) :
    f ((insert i T).image some) - f (T.image some) ≤
      f ((insert i S).image some) - f (S.image some) := by
  simpa only [Finset.image_insert] using
    hf.isPolymatroidRank.insert_sub_le_insert_sub (Finset.image_subset_image hST) (some i)

/-- **Independence step** (Csirmaz): if `S ⊆ T`, `S` is unauthorized, `insert i S` is authorized,
and `T` is authorized, then the marginal contribution of `i` to `T` is at least `1` smaller than its
marginal contribution to `S`. -/
theorem insert_sub_le_insert_sub_sub_one (hf : IsSecretSharingPolymatroid A f)
    {S T : Finset Party} (hST : S ⊆ T) {i : Party} (hS : ¬ A.authorized S)
    (hiS : A.authorized (insert i S)) (hT : A.authorized T) :
    f ((insert i T).image some) - f (T.image some) ≤
      f ((insert i S).image some) - f (S.image some) - 1 := by
  have hiT : A.authorized (insert i T) := A.mono (Finset.subset_insert i T) hT
  have h1 := hf.map_insert_none_of_authorized hT
  have h2 := hf.map_insert_none_of_authorized hiT
  have h3 := hf.map_insert_none_of_authorized hiS
  have h4 := hf.map_insert_none_of_not_authorized hS
  have hdr := hf.isPolymatroidRank.insert_sub_le_insert_sub
    (Finset.insert_subset_insert none (Finset.image_subset_image (f := some) hST)) (some i)
  simp only [Finset.image_insert] at h2 h3 hdr ⊢
  rw [Finset.insert_comm] at h2 h3
  linarith

/-- Subadditivity on party coalitions. -/
theorem map_union_le (hf : IsSecretSharingPolymatroid A f) (S T : Finset Party) :
    f ((S ∪ T).image some) ≤ f (S.image some) + f (T.image some) := by
  have h := hf.isPolymatroidRank.submodular (S.image some) (T.image some)
  have h0 := hf.isPolymatroidRank.nonneg (S.image some ∩ T.image some)
  rw [Finset.image_union]
  linarith

/-- Subadditivity of a secret-sharing polymatroid over a finite family of parties. -/
theorem map_image_some_le_sum (hf : IsSecretSharingPolymatroid A f) (S : Finset Party) :
    f (S.image some) ≤ ∑ i ∈ S, f {some i} := by
  induction S using Finset.induction_on with
  | empty => simp [hf.isPolymatroidRank.map_empty]
  | insert i S hi ih =>
    rw [Finset.sum_insert hi, Finset.insert_eq]
    have h := hf.map_union_le {i} S
    rw [Finset.image_singleton] at h
    linarith

end IsSecretSharingPolymatroid

end Polymatroid

/-! ### The Capocelli–De Santis–Gargano–Vaccaro bound for the path `P₄` -/

section PathFour

/-- The access structure of the path `P₄ = 0 — 1 — 2 — 3`: a coalition is authorized iff it
contains an edge `{0, 1}`, `{1, 2}`, or `{2, 3}`. -/
@[expose] def p4Access : AccessStructure (Fin 4) where
  authorized X := {0, 1} ⊆ X ∨ {1, 2} ⊆ X ∨ {2, 3} ⊆ X
  mono X Y hXY h := by
    rcases h with h | h | h
    exacts [Or.inl (h.trans hXY), Or.inr (Or.inl (h.trans hXY)), Or.inr (Or.inr (h.trans hXY))]

/-- Membership characterization of `p4Access`. -/
theorem p4Access_authorized_iff (X : Finset (Fin 4)) :
    p4Access.authorized X ↔ {0, 1} ⊆ X ∨ {1, 2} ⊆ X ∨ {2, 3} ⊆ X := Iff.rfl

instance : DecidablePred p4Access.authorized := fun X ↦
  decidable_of_iff _ (p4Access_authorized_iff X).symm

/-- **Capocelli–De Santis–Gargano–Vaccaro bound** (1993): for every secret-sharing polymatroid of
the path `P₄ = 0 — 1 — 2 — 3`, the two inner vertices satisfy `3 ≤ f {1, 2}`,
`3 ≤ f {1} + f {2}`, and hence `3 / 2 ≤ max (f {1}) (f {2})`. -/
theorem capocelli_p4_polymatroid_bound {f : Finset (Option (Fin 4)) → ℝ}
    (hf : IsSecretSharingPolymatroid p4Access f) :
    3 ≤ f {some 1, some 2} ∧ 3 ≤ f {some 1} + f {some 2} ∧
      3 / 2 ≤ max (f {some 1}) (f {some 2}) := by
  have s1 := hf.insert_sub_le_insert_sub_sub_one (S := {2}) (T := {2, 3}) (i := 1)
    (by decide) (by decide) (by decide) (by decide)
  have s2 := hf.map_union_le {2} {3}
  have s3 := hf.one_le_sub_of_authorized (X := {1, 3}) (Y := {1, 2, 3})
    (by decide) (by decide) (by decide)
  have s4 := hf.one_le_sub_of_authorized (X := {0, 3}) (Y := {0, 1, 3})
    (by decide) (by decide) (by decide)
  have s5 := hf.insert_sub_le_insert_sub (S := {3}) (T := {0, 3}) (by decide) 1
  have s6 := hf.map_union_le {1} {2}
  rw [show ({2} ∪ {3} : Finset (Fin 4)) = {2, 3} by decide] at s2
  rw [show ({1} ∪ {2} : Finset (Fin 4)) = {1, 2} by decide] at s6
  rw [show (insert 1 {0, 3} : Finset (Fin 4)) = {0, 1, 3} by decide] at s5
  simp only [Finset.image_insert, Finset.image_singleton] at s1 s2 s3 s4 s5 s6
  have hmax₁ := le_max_left (f {some 1}) (f {some 2})
  have hmax₂ := le_max_right (f {some 1}) (f {some 2})
  refine ⟨by linarith, by linarith, by linarith⟩

end PathFour

/-! ### Csirmaz's `Ω(n / log n)` lower bound -/

section Csirmaz

/-- Parties of Csirmaz's access structure: `k` main parties `Sum.inl a` and one auxiliary party
`Sum.inr S` for every nonempty proper subset `S` of the main parties, `k + 2 ^ k - 2` in total. -/
abbrev CsirmazParty (k : ℕ) := Fin k ⊕ {S : Finset (Fin k) // S.Nonempty ∧ S ≠ Finset.univ}

/-- Csirmaz's access structure: a coalition is authorized iff it contains all main parties, or it
contains an auxiliary party `Sum.inr S` together with all main parties in `S`. -/
@[expose] def csirmazAccess (k : ℕ) : AccessStructure (CsirmazParty k) where
  authorized X := (∀ a : Fin k, Sum.inl a ∈ X) ∨
    ∃ b : {S : Finset (Fin k) // S.Nonempty ∧ S ≠ Finset.univ},
      Sum.inr b ∈ X ∧ ∀ a ∈ b.1, Sum.inl a ∈ X
  mono X Y hXY h := by
    rcases h with h | ⟨b, hb, h⟩
    exacts [Or.inl fun a ↦ hXY (h a), Or.inr ⟨b, hXY hb, fun a ha ↦ hXY (h a ha)⟩]

/-- Membership characterization of `csirmazAccess`. -/
theorem csirmazAccess_authorized_iff (k : ℕ) (X : Finset (CsirmazParty k)) :
    (csirmazAccess k).authorized X ↔ (∀ a : Fin k, Sum.inl a ∈ X) ∨
      ∃ b : {S : Finset (Fin k) // S.Nonempty ∧ S ≠ Finset.univ},
        Sum.inr b ∈ X ∧ ∀ a ∈ b.1, Sum.inl a ∈ X := Iff.rfl

/-- The number of auxiliary parties is `2 ^ k - 2` for `0 < k`. -/
theorem card_csirmazAux {k : ℕ} (hk : 0 < k) :
    (Fintype.card {S : Finset (Fin k) // S.Nonempty ∧ S ≠ Finset.univ} : ℝ) = 2 ^ k - 2 := by
  have hne : (∅ : Finset (Fin k)) ≠ Finset.univ := by
    intro h
    have : (⟨0, hk⟩ : Fin k) ∈ (∅ : Finset (Fin k)) := h ▸ Finset.mem_univ _
    simp at this
  have hfilter : (Finset.univ.filter fun S : Finset (Fin k) ↦ S.Nonempty ∧ S ≠ Finset.univ) =
      Finset.univ \ {∅, Finset.univ} := by
    ext S
    simp [Finset.nonempty_iff_ne_empty, not_or]
  have hcard : Fintype.card {S : Finset (Fin k) // S.Nonempty ∧ S ≠ Finset.univ} + 2 = 2 ^ k := by
    rw [Fintype.card_subtype, hfilter, Finset.card_sdiff_of_subset (Finset.subset_univ _),
      Finset.card_univ, Fintype.card_finset, Fintype.card_fin, Finset.card_pair hne]
    have : 2 ≤ 2 ^ k := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
    omega
  have := congrArg (Nat.cast : ℕ → ℝ) hcard
  push_cast at this
  linarith

private lemma csirmaz_potential {k : ℕ} {f : Finset (Option (CsirmazParty k)) → ℝ}
    (hf : IsSecretSharingPolymatroid (csirmazAccess k) f)
    (𝒯 : Finset {S : Finset (Fin k) // S.Nonempty ∧ S ≠ Finset.univ}) :
    f (((Finset.univ.image (Sum.inl : Fin k → CsirmazParty k)) ∪ 𝒯.image Sum.inr).image some) -
        f ((𝒯.image (Sum.inr : _ → CsirmazParty k)).image some) ≤
      f ((Finset.univ.image (Sum.inl : Fin k → CsirmazParty k)).image some) - 𝒯.card := by
  set Aset : Finset (CsirmazParty k) := Finset.univ.image Sum.inl with hAset
  induction 𝒯 using Finset.strongInduction with
  | H 𝒯 ih =>
    rcases 𝒯.eq_empty_or_nonempty with rfl | hne
    · simp [hf.isPolymatroidRank.map_empty]
    obtain ⟨b, hb, hmin⟩ := 𝒯.exists_min_image (fun b ↦ b.1.card) hne
    set 𝒯' := 𝒯.erase b with h𝒯'
    have ih' := ih 𝒯' (Finset.erase_ssubset hb)
    set S : Finset (CsirmazParty k) := b.1.image Sum.inl ∪ 𝒯'.image Sum.inr with hS
    set T : Finset (CsirmazParty k) := Aset ∪ 𝒯'.image Sum.inr with hT
    have hST : S ⊆ T :=
      Finset.union_subset_union (Finset.image_subset_image (Finset.subset_univ _)) le_rfl
    have hSna : ¬ (csirmazAccess k).authorized S := by
      rintro (h | ⟨b', hb', hsub⟩)
      · apply b.2.2
        ext a
        simpa [hS] using h a
      · have hb'T : b' ∈ 𝒯' := by simpa [hS] using hb'
        have hsub' : b'.1 ⊆ b.1 := fun a ha ↦ by simpa [hS] using hsub a ha
        rw [h𝒯', Finset.mem_erase] at hb'T
        exact hb'T.1 (Subtype.ext (Finset.eq_of_subset_of_card_le hsub' (hmin b' hb'T.2)))
    have hiS : (csirmazAccess k).authorized (insert (Sum.inr b) S) :=
      Or.inr ⟨b, Finset.mem_insert_self _ _, fun a ha ↦
        Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_image_of_mem _ ha))⟩
    have hTa : (csirmazAccess k).authorized T :=
      Or.inl fun a ↦ Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ a))
    have step := hf.insert_sub_le_insert_sub_sub_one hST hSna hiS hTa
    have dr := hf.insert_sub_le_insert_sub (S := 𝒯'.image Sum.inr) (T := S)
      Finset.subset_union_right (Sum.inr b)
    have e1 : insert (Sum.inr b) (𝒯'.image Sum.inr) = 𝒯.image (Sum.inr : _ → CsirmazParty k) := by
      rw [← Finset.image_insert, h𝒯', Finset.insert_erase hb]
    have e2 : insert (Sum.inr b) T = Aset ∪ 𝒯.image Sum.inr := by
      rw [hT, ← Finset.union_insert, e1]
    have hcard : ((𝒯'.card : ℕ) : ℝ) + 1 = 𝒯.card := by
      rw [h𝒯']; exact_mod_cast Finset.card_erase_add_one hb
    rw [e1] at dr
    rw [e2] at step
    linarith

/-- **Csirmaz's sum bound** (1997): for every secret-sharing polymatroid of Csirmaz's access
structure on `k + 2 ^ k - 2` parties, the `k` main parties have joint rank, and hence total
normalized share size, at least `2 ^ k - 2`. -/
theorem csirmaz_polymatroid_sum_bound (k : ℕ) {f : Finset (Option (CsirmazParty k)) → ℝ}
    (hf : IsSecretSharingPolymatroid (csirmazAccess k) f) :
    (2 ^ k - 2 : ℝ) ≤ f ((Finset.univ.image (Sum.inl : Fin k → CsirmazParty k)).image some) ∧
      (2 ^ k - 2 : ℝ) ≤ ∑ a : Fin k, f {some (Sum.inl a)} := by
  have h1 : (2 ^ k - 2 : ℝ) ≤
      f ((Finset.univ.image (Sum.inl : Fin k → CsirmazParty k)).image some) := by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · have := hf.isPolymatroidRank.nonneg
        ((Finset.univ.image (Sum.inl : Fin 0 → CsirmazParty 0)).image some)
      norm_num at this ⊢
      linarith
    have hpot := csirmaz_potential hf Finset.univ
    have hmono := hf.isPolymatroidRank.mono (Finset.image_subset_image (f := some)
      (Finset.subset_union_right (s₁ := Finset.univ.image (Sum.inl : Fin k → CsirmazParty k))
        (s₂ := (Finset.univ : Finset {S : Finset (Fin k) // S.Nonempty ∧ S ≠ Finset.univ}).image
          Sum.inr)))
    rw [Finset.card_univ, card_csirmazAux hk] at hpot
    linarith
  refine ⟨h1, h1.trans ?_⟩
  refine (hf.map_image_some_le_sum _).trans_eq ?_
  rw [Finset.sum_image fun _ _ _ _ h ↦ Sum.inl_injective h]

/-- **Csirmaz's maximal share bound** (1997): some main party of Csirmaz's access structure has
normalized share size at least `(2 ^ k - 2) / k`. -/
theorem csirmaz_polymatroid_max_bound (k : ℕ) (hk : 0 < k)
    {f : Finset (Option (CsirmazParty k)) → ℝ}
    (hf : IsSecretSharingPolymatroid (csirmazAccess k) f) :
    ∃ a : Fin k, (2 ^ k - 2 : ℝ) / k ≤ f {some (Sum.inl a)} := by
  have hsum := (csirmaz_polymatroid_sum_bound k hf).2
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  obtain ⟨a, -, ha⟩ := Finset.exists_le_of_sum_le (s := (Finset.univ : Finset (Fin k)))
    Finset.univ_nonempty (f := fun _ ↦ (2 ^ k - 2 : ℝ) / k) (g := fun a ↦ f {some (Sum.inl a)})
    (by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_div_cancel₀ _ (by exact_mod_cast hk.ne')]
      exact hsum)
  exact ⟨a, ha⟩

/-- **Csirmaz's `Ω(n / log n)` bound**: for Csirmaz's access structure on `N = k + 2 ^ k - 2`
parties, some party has normalized share size at least `(N - k) / log₂ (N + 2)`, which is
`Ω(N / log N)` since `k ≤ log₂ (N + 2)`. -/
theorem csirmaz_polymatroid_log_bound (k : ℕ) (hk : 0 < k)
    {f : Finset (Option (CsirmazParty k)) → ℝ}
    (hf : IsSecretSharingPolymatroid (csirmazAccess k) f) :
    ∃ p : CsirmazParty k,
      ((Fintype.card (CsirmazParty k) : ℝ) - k) /
          Real.logb 2 ((Fintype.card (CsirmazParty k) : ℝ) + 2) ≤ f {some p} := by
  obtain ⟨a, ha⟩ := csirmaz_polymatroid_max_bound k hk hf
  refine ⟨Sum.inl a, le_trans ?_ ha⟩
  have hN : (Fintype.card (CsirmazParty k) : ℝ) = k + (2 ^ k - 2) := by
    rw [Fintype.card_sum, Fintype.card_fin, Nat.cast_add, card_csirmazAux hk]
  rw [hN, add_sub_cancel_left]
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have h2k : (2 : ℝ) ≤ 2 ^ k := by
    calc (2 : ℝ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) hk
  have hlog : (k : ℝ) ≤ Real.logb 2 (k + (2 ^ k - 2) + 2) := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity), Real.rpow_natCast]
    linarith
  exact div_le_div_of_nonneg_left (by linarith) hk' hlog

end Csirmaz

/-! ### The entropic bridge from perfect secret-sharing schemes -/

section EntropyHelpers

private lemma pmfShannonEntropyReal_map_congr {α β γ : Type*} [Fintype β] [Fintype γ]
    (p : PMF α) {g : α → β} {h : α → γ} (φ : γ → β) (ψ : β → γ)
    (hg : ∀ a, g a = φ (h a)) (hh : ∀ a, h a = ψ (g a)) :
    pmfShannonEntropyReal (p.map g) = pmfShannonEntropyReal (p.map h) := by
  have e1 : p.map g = (p.map h).map φ := by
    rw [PMF.map_comp]; congr 1; funext a; exact hg a
  have e2 : p.map h = (p.map g).map ψ := by
    rw [PMF.map_comp]; congr 1; funext a; exact hh a
  refine le_antisymm ?_ ?_
  · rw [e1]; exact pmfShannonEntropyReal_map_le _ _
  · rw [e2]; exact pmfShannonEntropyReal_map_le _ _

private lemma subsetEntropyReal_toMeasure_eq {I : Type*} [DecidableEq I] {X : I → Type*}
    [∀ i, Fintype (X i)] [∀ i, MeasurableSpace (X i)] [∀ i, MeasurableSingletonClass (X i)]
    (p : PMF (∀ i, X i)) (S : Finset I) :
    subsetEntropyReal p.toMeasure S = pmfShannonEntropyReal (p.map S.restrict) := by
  have hmeas : Measurable (S.restrict : (∀ i, X i) → ∀ i : S, X i) :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1
  rw [subsetEntropyReal_eq_shannonEntropyReal, PMF.toMeasure_map _ p hmeas,
    shannonEntropyReal_toMeasure]

private lemma pmfShannonEntropyReal_map_restrict_singleton {I : Type*} [DecidableEq I]
    {X : I → Type*} [∀ i, Fintype (X i)] (p : PMF (∀ i, X i)) (o : I) :
    pmfShannonEntropyReal (p.map ({o} : Finset I).restrict) =
      pmfShannonEntropyReal (p.map fun ω ↦ ω o) :=
  pmfShannonEntropyReal_map_congr p
    (fun x j ↦ cast (congrArg X (Finset.mem_singleton.mp j.2).symm) x)
    (fun w ↦ w ⟨o, Finset.mem_singleton_self o⟩)
    (fun ω ↦ by
      funext ⟨j, hj⟩
      obtain rfl := Finset.mem_singleton.mp hj
      exact (cast_eq _ _).symm)
    (fun _ ↦ rfl)

private lemma pmf_bind_map_prod_apply {α β : Type*} (q₁ : PMF α) (q₂ : PMF β) (a₀ : α)
    (b₀ : β) : (q₁.bind fun a ↦ q₂.map fun b ↦ (a, b)) (a₀, b₀) = q₁ a₀ * q₂ b₀ := by
  classical
  rw [PMF.bind_apply, tsum_eq_single a₀]
  · congr 1
    rw [PMF.map_apply, tsum_eq_single b₀]
    · simp
    · intro b hb; simp [hb.symm]
  · intro a ha
    have h0 : (q₂.map fun b ↦ (a, b)) (a₀, b₀) = 0 := by
      rw [PMF.apply_eq_zero_iff, PMF.support_map]
      rintro ⟨b, _, heq⟩
      exact ha (Prod.mk.inj heq).1
    rw [h0, mul_zero]

private lemma pmfShannonEntropyReal_bind_map_prod {α β : Type*} [Fintype α] [Fintype β]
    (q₁ : PMF α) (q₂ : PMF β) :
    pmfShannonEntropyReal (q₁.bind fun a ↦ q₂.map fun b ↦ (a, b)) =
      pmfShannonEntropyReal q₁ + pmfShannonEntropyReal q₂ := by
  rw [pmfShannonEntropyReal_def, Fintype.sum_prod_type]
  have hterm : ∀ (a : α) (b : β),
      Real.negMulLog (((q₁.bind fun a' ↦ q₂.map fun b' ↦ (a', b')) (a, b)).toReal) =
        (q₂ b).toReal * Real.negMulLog (q₁ a).toReal +
          (q₁ a).toReal * Real.negMulLog (q₂ b).toReal := fun a b ↦ by
    rw [pmf_bind_map_prod_apply, ENNReal.toReal_mul, Real.negMulLog_mul]
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
    q₂.sum_toReal_eq_one, one_mul, q₁.sum_toReal_eq_one, one_mul, ← pmfShannonEntropyReal_def]

/-- Every subset-entropy profile of a joint law on finitely many finite coordinates is an
entropic polymatroid rank function. -/
private lemma isEntropicRank_subsetEntropyReal {I : Type*} [Finite I]
    {X : I → Type*} [∀ i, Fintype (X i)] [∀ i, MeasurableSpace (X i)]
    [∀ i, MeasurableSingletonClass (X i)] (p : PMF (∀ i, X i)) :
    PaperLib.InformationTheory.IsEntropicRank (subsetEntropyReal p.toMeasure) := by
  classical
  have := Fintype.ofFinite I
  let e : ∀ i, X i → Fin (Fintype.card (Σ i, X i) + 1) := fun i x ↦
    Fin.castSucc (Fintype.equivFin (Σ i, X i) ⟨i, x⟩)
  have he : ∀ i, Function.Injective (e i) := fun i x y hxy ↦ by
    have h := (Fintype.equivFin (Σ i, X i)).injective (Fin.castSucc_injective _ hxy)
    simpa using h
  refine PaperLib.InformationTheory.isEntropicRank_iff.mpr
    ⟨_, Nat.succ_pos _, p.map fun ω i ↦ e i (ω i), fun S ↦ ?_⟩
  rw [subsetEntropyReal_toMeasure_eq, subsetEntropyReal_toMeasure_eq, PMF.map_comp]
  have hcomp : (S.restrict ∘ fun ω i ↦ e i (ω i)) =
      (fun w (i : S) ↦ e i.1 (w i)) ∘ (S.restrict : (∀ i, X i) → ∀ i : S, X i) := rfl
  have hinj : Function.Injective fun (w : ∀ i : S, X i) (i : S) ↦ e i.1 (w i) := fun w₁ w₂ hw ↦
    funext fun i ↦ he i.1 (congrFun hw i)
  rw [hcomp, ← PMF.map_comp]
  exact (pmfShannonEntropyReal_map_of_injective _ hinj).symm

end EntropyHelpers

section Bridge

universe u v w

variable {Secret : Type u} {Key : Type v} {Party : Type w} {Share : Party → Type u}

/-- Coordinate alphabets of the joint secret/share profile of a secret-sharing scheme: the secret
alphabet at `none` and the share alphabet of party `i` at `some i`. -/
def SchemeCoord (Secret : Type u) (Share : Party → Type u) : Option Party → Type u
  | none => Secret
  | some i => Share i

instance SchemeCoord.instFintype [Fintype Secret] [∀ i, Fintype (Share i)] :
    ∀ o : Option Party, Fintype (SchemeCoord Secret Share o)
  | none => inferInstanceAs (Fintype Secret)
  | some i => inferInstanceAs (Fintype (Share i))

instance SchemeCoord.instMeasurableSpace (o : Option Party) :
    MeasurableSpace (SchemeCoord Secret Share o) := ⊤

instance SchemeCoord.instDiscreteMeasurableSpace (o : Option Party) :
    DiscreteMeasurableSpace (SchemeCoord Secret Share o) := ⟨fun _ ↦ trivial⟩

/-- The joint secret/share outcome of a scheme on key `k` and secret `m`. -/
def schemeOutcome (scheme : AccessScheme Secret Key Party Share) (k : Key) (m : Secret) :
    ∀ o : Option Party, SchemeCoord Secret Share o
  | none => m
  | some i => scheme.share k m i

/-- The joint law of the secret (drawn from `μ`) and all shares (with key drawn from `P`). -/
def schemeJointLaw (scheme : AccessScheme Secret Key Party Share) (P : PMF Key)
    (μ : PMF Secret) : PMF (∀ o : Option Party, SchemeCoord Secret Share o) :=
  (μ.bind fun m ↦ P.map fun k ↦ (m, k)).map fun mk ↦ schemeOutcome scheme mk.2 mk.1

/-- The normalized joint-entropy profile `T ↦ H((X_o)_{o ∈ T}) / H(secret)` of a scheme. -/
def schemeRank [Fintype Secret] [∀ i, Fintype (Share i)]
    (scheme : AccessScheme Secret Key Party Share) (P : PMF Key) (μ : PMF Secret)
    (T : Finset (Option Party)) : ℝ :=
  subsetEntropyReal (schemeJointLaw scheme P μ).toMeasure T / pmfShannonEntropyReal μ

private lemma schemeBase_map_fst (P : PMF Key) (μ : PMF Secret) :
    (μ.bind fun m ↦ P.map fun k ↦ (m, k)).map Prod.fst = μ := by
  rw [PMF.map_bind, show (fun m ↦ (P.map fun k ↦ (m, k)).map Prod.fst) = PMF.pure from
    funext fun m ↦ by rw [PMF.map_comp]; exact PMF.map_const P m, PMF.bind_pure]

variable [Fintype Secret] [∀ i, Fintype (Share i)] [DecidableEq Party]

omit [DecidableEq Party] in
private lemma subsetEntropyReal_schemeJointLaw_none
    (scheme : AccessScheme Secret Key Party Share) (P : PMF Key) (μ : PMF Secret) :
    subsetEntropyReal (schemeJointLaw scheme P μ).toMeasure {none} = pmfShannonEntropyReal μ := by
  classical
  rw [subsetEntropyReal_toMeasure_eq, pmfShannonEntropyReal_map_restrict_singleton,
    schemeJointLaw, PMF.map_comp]
  exact congrArg pmfShannonEntropyReal (schemeBase_map_fst P μ)

omit [DecidableEq Party] in
private lemma subsetEntropyReal_schemeJointLaw_some_le
    (scheme : AccessScheme Secret Key Party Share) (P : PMF Key) (μ : PMF Secret) (i : Party) :
    subsetEntropyReal (schemeJointLaw scheme P μ).toMeasure {some i} ≤
      Real.log (Fintype.card (Share i)) := by
  classical
  rw [subsetEntropyReal_toMeasure_eq, pmfShannonEntropyReal_map_restrict_singleton]
  exact pmfShannonEntropyReal_le_log_card _

/-- The view map `(m, k) ↦ (share k m i)_{i ∈ X}` of a coalition `X`. -/
private def schemeView (scheme : AccessScheme Secret Key Party Share) (X : Finset Party)
    (mk : Secret × Key) : ∀ i : X, Share i.1 :=
  fun i ↦ scheme.share mk.2 mk.1 i.1

private lemma subsetEntropyReal_schemeJointLaw_image
    (scheme : AccessScheme Secret Key Party Share) (P : PMF Key) (μ : PMF Secret)
    (X : Finset Party) :
    subsetEntropyReal (schemeJointLaw scheme P μ).toMeasure (X.image some) =
      pmfShannonEntropyReal ((μ.bind fun m ↦ P.map fun k ↦ (m, k)).map (schemeView scheme X)) := by
  rw [subsetEntropyReal_toMeasure_eq, schemeJointLaw, PMF.map_comp]
  refine pmfShannonEntropyReal_map_congr _
    (fun w j ↦ match j with
      | ⟨none, h⟩ => absurd h (by simp)
      | ⟨some i, h⟩ => w ⟨i, by simpa using h⟩)
    (fun u i ↦ u ⟨some i.1, Finset.mem_image_of_mem _ i.2⟩) (fun mk ↦ ?_) (fun _ ↦ rfl)
  funext ⟨j, hj⟩
  cases j with
  | none => simp at hj
  | some i => rfl

private lemma subsetEntropyReal_schemeJointLaw_insert_none
    (scheme : AccessScheme Secret Key Party Share) (P : PMF Key) (μ : PMF Secret)
    (X : Finset Party) :
    subsetEntropyReal (schemeJointLaw scheme P μ).toMeasure (insert none (X.image some)) =
      pmfShannonEntropyReal ((μ.bind fun m ↦ P.map fun k ↦ (m, k)).map
        fun mk ↦ (mk.1, schemeView scheme X mk)) := by
  rw [subsetEntropyReal_toMeasure_eq, schemeJointLaw, PMF.map_comp]
  refine pmfShannonEntropyReal_map_congr _
    (fun w j ↦ match j with
      | ⟨none, _⟩ => w.1
      | ⟨some i, h⟩ => w.2 ⟨i, by simpa using h⟩)
    (fun u ↦ (u ⟨none, Finset.mem_insert_self _ _⟩,
      fun i ↦ u ⟨some i.1, Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ i.2)⟩))
    (fun mk ↦ ?_) (fun _ ↦ rfl)
  funext ⟨j, hj⟩
  cases j with
  | none => rfl
  | some i => rfl

private lemma subsetEntropyReal_insert_none_of_authorized
    (scheme : AccessScheme Secret Key Party Share) (P : PMF Key) (μ : PMF Secret)
    {X : Finset Party} (hX : scheme.access.authorized X) :
    subsetEntropyReal (schemeJointLaw scheme P μ).toMeasure (insert none (X.image some)) =
      subsetEntropyReal (schemeJointLaw scheme P μ).toMeasure (X.image some) := by
  rw [subsetEntropyReal_schemeJointLaw_insert_none, subsetEntropyReal_schemeJointLaw_image]
  exact pmfShannonEntropyReal_map_congr _ (fun w ↦ (scheme.reconstruct X w, w)) Prod.snd
    (fun mk ↦ congrArg (·, schemeView scheme X mk) (scheme.correct mk.2 mk.1 X hX).symm)
    (fun _ ↦ rfl)

private lemma subsetEntropyReal_insert_none_of_not_authorized
    (scheme : AccessScheme Secret Key Party Share) {P : PMF Key} (hP : P ∈ scheme.sources)
    (μ : PMF Secret) {X : Finset Party} (hX : ¬ scheme.access.authorized X) :
    subsetEntropyReal (schemeJointLaw scheme P μ).toMeasure (insert none (X.image some)) =
      subsetEntropyReal (schemeJointLaw scheme P μ).toMeasure (X.image some) +
        pmfShannonEntropyReal μ := by
  obtain ⟨m₀, -⟩ := μ.support_nonempty
  have hview : ∀ m, scheme.viewDist P X m = scheme.viewDist P X m₀ := fun m ↦
    scheme.viewDist_eq_of_not_authorized hP hX m m₀
  have h1 : (μ.bind fun m ↦ P.map fun k ↦ (m, k)).map (fun mk ↦ (mk.1, schemeView scheme X mk)) =
      μ.bind fun m ↦ (scheme.viewDist P X m₀).map fun v ↦ (m, v) := by
    rw [PMF.map_bind]
    congr 1
    funext m
    rw [← hview m, PMF.map_comp]
    simp only [AccessScheme.viewDist, AccessStructure.viewDistOf, PMF.map_comp]
    rfl
  have h2 : (μ.bind fun m ↦ P.map fun k ↦ (m, k)).map (schemeView scheme X) =
      scheme.viewDist P X m₀ := by
    rw [PMF.map_bind, show (fun m ↦ (P.map fun k ↦ (m, k)).map (schemeView scheme X)) =
        fun _ ↦ scheme.viewDist P X m₀ from funext fun m ↦ by
          rw [← hview m, PMF.map_comp]; rfl]
    exact PMF.bind_const _ _
  rw [subsetEntropyReal_schemeJointLaw_insert_none, subsetEntropyReal_schemeJointLaw_image, h1, h2,
    pmfShannonEntropyReal_bind_map_prod, add_comm]

/-- **Entropic bridge, polymatroid part**: for every perfect secret-sharing scheme, allowed key
source `P`, and secret prior `μ` of positive entropy, the normalized joint-entropy profile
`schemeRank scheme P μ` is a secret-sharing polymatroid for `scheme.access`. -/
theorem isSecretSharingPolymatroid_schemeRank (scheme : AccessScheme Secret Key Party Share)
    {P : PMF Key} (hP : P ∈ scheme.sources) (μ : PMF Secret) (hμ : 0 < pmfShannonEntropyReal μ) :
    IsSecretSharingPolymatroid scheme.access (schemeRank scheme P μ) := by
  have hne : pmfShannonEntropyReal μ ≠ 0 := hμ.ne'
  refine ⟨?_, ?_, fun X hX ↦ ?_, fun X hX ↦ ?_⟩
  · have := (isPolymatroidRank_subsetEntropyReal (schemeJointLaw scheme P μ).toMeasure).const_mul
      (inv_nonneg.2 hμ.le)
    convert this using 1
    funext T
    rw [schemeRank, div_eq_inv_mul]
  · rw [schemeRank, subsetEntropyReal_schemeJointLaw_none, div_self hne]
  · simp only [schemeRank]
    rw [subsetEntropyReal_insert_none_of_authorized _ _ _ hX]
  · simp only [schemeRank]
    rw [subsetEntropyReal_insert_none_of_not_authorized _ hP _ hX, add_div, div_self hne]

omit [DecidableEq Party] in
/-- **Entropic bridge, entropic part**: the unnormalized joint-entropy profile of a scheme on
finitely many parties is an entropic polymatroid rank function. -/
theorem isEntropicRank_mul_schemeRank [Finite Party]
    (scheme : AccessScheme Secret Key Party Share) (P : PMF Key) (μ : PMF Secret)
    (hμ : 0 < pmfShannonEntropyReal μ) :
    PaperLib.InformationTheory.IsEntropicRank
      fun T ↦ pmfShannonEntropyReal μ * schemeRank scheme P μ T := by
  have := isEntropicRank_subsetEntropyReal (schemeJointLaw scheme P μ)
  convert this using 1
  funext T
  rw [schemeRank, mul_div_cancel₀ _ hμ.ne']

omit [DecidableEq Party] in
/-- **Entropic bridge, share-size part**: the normalized entropy of the share of party `i` is at
most `log |Share i| / H(μ)`. -/
theorem schemeRank_some_le (scheme : AccessScheme Secret Key Party Share) (P : PMF Key)
    (μ : PMF Secret) (i : Party) :
    schemeRank scheme P μ {some i} ≤
      Real.log (Fintype.card (Share i)) / pmfShannonEntropyReal μ :=
  div_le_div_of_nonneg_right (subsetEntropyReal_schemeJointLaw_some_le scheme P μ i)
    (pmfShannonEntropyReal_nonneg μ)

/-- **Entropic bridge** (bundled): the normalized joint-entropy profile of a perfect
secret-sharing scheme is a secret-sharing polymatroid whose rescaling by `H(μ)` is entropic and
whose singleton values are bounded by the normalized logarithmic share sizes. -/
theorem isSecretSharingPolymatroid_of_accessScheme [Finite Party]
    (scheme : AccessScheme Secret Key Party Share) {P : PMF Key} (hP : P ∈ scheme.sources)
    (μ : PMF Secret) (hμ : 0 < pmfShannonEntropyReal μ) :
    IsSecretSharingPolymatroid scheme.access (schemeRank scheme P μ) ∧
      PaperLib.InformationTheory.IsEntropicRank
        (fun T ↦ pmfShannonEntropyReal μ * schemeRank scheme P μ T) ∧
      ∀ i : Party, schemeRank scheme P μ {some i} ≤
        Real.log (Fintype.card (Share i)) / pmfShannonEntropyReal μ :=
  ⟨isSecretSharingPolymatroid_schemeRank scheme hP μ hμ,
    isEntropicRank_mul_schemeRank scheme P μ hμ, schemeRank_some_le scheme P μ⟩

/-- The uniform secret prior on a set of at least two secrets has positive entropy
`log |Secret|`. -/
theorem pmfShannonEntropyReal_uniformFintype [Nonempty Secret] :
    pmfShannonEntropyReal (PMF.uniformFintype Secret) = Real.log (Fintype.card Secret) :=
  (pmfShannonEntropyReal_eq_log_card_iff _).mpr rfl

omit [DecidableEq Party] in
/-- **Share-size corollary**: for a uniform secret on at least two values, a normalized lower
bound `c ≤ schemeRank … {some i}` yields the cardinality bound `|Secret| ^ c ≤ |Share i|`. -/
theorem card_rpow_le_card_share [Nonempty Secret] (scheme : AccessScheme Secret Key Party Share)
    (P : PMF Key) (hSecret : 2 ≤ Fintype.card Secret) (i : Party) {c : ℝ}
    (hc : c ≤ schemeRank scheme P (PMF.uniformFintype Secret) {some i}) :
    (Fintype.card Secret : ℝ) ^ c ≤ Fintype.card (Share i) := by
  have hL : 0 < Real.log (Fintype.card Secret) :=
    Real.log_pos (by exact_mod_cast Nat.lt_of_lt_of_le one_lt_two hSecret)
  have hb := schemeRank_some_le scheme P (PMF.uniformFintype Secret) i
  rw [pmfShannonEntropyReal_uniformFintype] at hb
  have hcL : c * Real.log (Fintype.card Secret) ≤ Real.log (Fintype.card (Share i)) :=
    (le_div_iff₀ hL).mp (hc.trans hb)
  obtain ⟨k, -⟩ := P.support_nonempty
  have : Nonempty (Share i) := ⟨scheme.share k (Classical.arbitrary Secret) i⟩
  have hpos : (0 : ℝ) < Fintype.card (Share i) := by exact_mod_cast Fintype.card_pos
  have hS : (0 : ℝ) < Fintype.card Secret := by exact_mod_cast Fintype.card_pos
  rw [Real.rpow_def_of_pos hS, mul_comm]
  calc Real.exp (c * Real.log (Fintype.card Secret))
      ≤ Real.exp (Real.log (Fintype.card (Share i))) := Real.exp_le_exp.mpr hcL
    _ = Fintype.card (Share i) := Real.exp_log hpos

end Bridge

/-! ### Share-size lower bounds for perfect secret-sharing schemes -/

section SchemeBounds

universe u v

variable {Secret : Type u} {Key : Type v} [Fintype Secret] [Nonempty Secret]

/-- **Capocelli–De Santis–Gargano–Vaccaro bound for schemes**: every perfect secret-sharing scheme
realizing the path `P₄` with a uniform secret on at least two values has
`|Secret| ^ (3 / 2) ≤ max |Share 1| |Share 2|`. -/
theorem capocelli_p4_accessScheme_bound {Share : Fin 4 → Type u} [∀ i, Fintype (Share i)]
    (scheme : AccessScheme Secret Key (Fin 4) Share) (hacc : scheme.access = p4Access)
    {P : PMF Key} (hP : P ∈ scheme.sources) (hSecret : 2 ≤ Fintype.card Secret) :
    (Fintype.card Secret : ℝ) ^ (3 / 2 : ℝ) ≤
      ((max (Fintype.card (Share 1)) (Fintype.card (Share 2)) : ℕ) : ℝ) := by
  have hμ : 0 < pmfShannonEntropyReal (PMF.uniformFintype Secret) := by
    rw [pmfShannonEntropyReal_uniformFintype]
    exact Real.log_pos (by exact_mod_cast Nat.lt_of_lt_of_le one_lt_two hSecret)
  have hf := isSecretSharingPolymatroid_schemeRank scheme hP _ hμ
  rw [hacc] at hf
  obtain ⟨-, -, hmax⟩ := capocelli_p4_polymatroid_bound hf
  rcases le_max_iff.mp hmax with h | h
  · exact (card_rpow_le_card_share scheme P hSecret 1 h).trans
      (by exact_mod_cast le_max_left _ _)
  · exact (card_rpow_le_card_share scheme P hSecret 2 h).trans
      (by exact_mod_cast le_max_right _ _)

/-- **Csirmaz's bound for schemes**: every perfect secret-sharing scheme realizing Csirmaz's
access structure with a uniform secret on at least two values has a main party with
`|Secret| ^ ((2 ^ k - 2) / k) ≤ |Share|`. -/
theorem csirmaz_accessScheme_bound (k : ℕ) (hk : 0 < k) {Share : CsirmazParty k → Type u}
    [∀ i, Fintype (Share i)] (scheme : AccessScheme Secret Key (CsirmazParty k) Share)
    (hacc : scheme.access = csirmazAccess k) {P : PMF Key} (hP : P ∈ scheme.sources)
    (hSecret : 2 ≤ Fintype.card Secret) :
    ∃ a : Fin k, (Fintype.card Secret : ℝ) ^ ((2 ^ k - 2 : ℝ) / k) ≤
      Fintype.card (Share (Sum.inl a)) := by
  have hμ : 0 < pmfShannonEntropyReal (PMF.uniformFintype Secret) := by
    rw [pmfShannonEntropyReal_uniformFintype]
    exact Real.log_pos (by exact_mod_cast Nat.lt_of_lt_of_le one_lt_two hSecret)
  have hf := isSecretSharingPolymatroid_schemeRank scheme hP _ hμ
  rw [hacc] at hf
  obtain ⟨a, ha⟩ := csirmaz_polymatroid_max_bound k hk hf
  exact ⟨a, card_rpow_le_card_share scheme P hSecret _ ha⟩

end SchemeBounds

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Share alphabets of the explicit `P₄` scheme: two bits for party `1`, one bit otherwise. -/
def p4WitnessShare : Fin 4 → Type
  | ⟨1, _⟩ => ZMod 2 × ZMod 2
  | _ => ZMod 2

instance p4WitnessShare.instFintype : ∀ i, Fintype (p4WitnessShare i)
  | ⟨0, _⟩ => inferInstanceAs (Fintype (ZMod 2))
  | ⟨1, _⟩ => inferInstanceAs (Fintype (ZMod 2 × ZMod 2))
  | ⟨_ + 2, _⟩ => inferInstanceAs (Fintype (ZMod 2))

/-- Sharing map of the explicit `P₄` scheme with key `(r₁, r₂)` and secret `s`:
`S₀ = r₁`, `S₁ = (s + r₁, s + r₂)`, `S₂ = r₂`, `S₃ = s + r₂`. -/
def p4WitnessShareMap (k : ZMod 2 × ZMod 2) (m : ZMod 2) : ∀ i : Fin 4, p4WitnessShare i
  | ⟨0, _⟩ => k.1
  | ⟨1, _⟩ => (m + k.1, m + k.2)
  | ⟨2, _⟩ => k.2
  | ⟨3, _⟩ => m + k.2
  | ⟨_ + 4, h⟩ => absurd h (by omega)

/-- Reconstruction map of the explicit `P₄` scheme. -/
def p4WitnessReconstruct (s : Finset (Fin 4)) (v : ∀ i : s, p4WitnessShare i.1) : ZMod 2 :=
  if h₀₁ : 0 ∈ s ∧ 1 ∈ s then
    (show ZMod 2 × ZMod 2 from v ⟨1, h₀₁.2⟩).1 - (show ZMod 2 from v ⟨0, h₀₁.1⟩)
  else if h₁₂ : 1 ∈ s ∧ 2 ∈ s then
    (show ZMod 2 × ZMod 2 from v ⟨1, h₁₂.1⟩).2 - (show ZMod 2 from v ⟨2, h₁₂.2⟩)
  else if h₂₃ : 2 ∈ s ∧ 3 ∈ s then
    (show ZMod 2 from v ⟨3, h₂₃.2⟩) - (show ZMod 2 from v ⟨2, h₂₃.1⟩)
  else 0

private lemma uniformFintype_map_equiv {K : Type*} [Fintype K] [Nonempty K] (τ : K ≃ K) :
    (PMF.uniformFintype K).map τ = PMF.uniformFintype K := by
  classical
  ext x
  rw [PMF.map_apply, tsum_eq_single (τ.symm x)]
  · simp
  · intro k hk
    exact ite_eq_right_iff.mpr fun h ↦ absurd (by simp [h]) hk

private lemma viewDistOf_uniform_eq_of_equiv {Secret Key Party : Type*} [Fintype Key]
    [Nonempty Key] {Share : Party → Type*} (share : Key → Secret → ∀ i, Share i)
    (s : Finset Party) (m₀ m₁ : Secret) (τ : Key ≃ Key)
    (hτ : ∀ k, ∀ i ∈ s, share k m₁ i = share (τ k) m₀ i) :
    AccessStructure.viewDistOf (PMF.uniformFintype Key) share s m₁ =
      AccessStructure.viewDistOf (PMF.uniformFintype Key) share s m₀ := by
  have hfun : (fun k (i : s) ↦ share k m₁ i.1) = (fun k (i : s) ↦ share k m₀ i.1) ∘ τ :=
    funext fun k ↦ funext fun i ↦ hτ k i.1 i.2
  simp only [AccessStructure.viewDistOf]
  rw [hfun, ← PMF.map_comp, uniformFintype_map_equiv]

private lemma p4Access_not_authorized_cases (s : Finset (Fin 4)) (hs : ¬ p4Access.authorized s) :
    s ⊆ {0, 2} ∨ s ⊆ {0, 3} ∨ s ⊆ {1, 3} := by
  revert s
  decide

/-- An explicit perfect secret-sharing scheme realizing `P₄` over `ZMod 2` with share sizes
`(2, 4, 2, 2)`, a uniform key `(r₁, r₂)`, and shares `S₀ = r₁`, `S₁ = (s + r₁, s + r₂)`,
`S₂ = r₂`, `S₃ = s + r₂`. -/
def p4WitnessScheme : AccessScheme (ZMod 2) (ZMod 2 × ZMod 2) (Fin 4) p4WitnessShare where
  access := p4Access
  sources := {PMF.uniformFintype _}
  share := p4WitnessShareMap
  reconstruct := p4WitnessReconstruct
  correct k m s hs := by
    rw [p4Access_authorized_iff] at hs
    simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff] at hs
    unfold p4WitnessReconstruct
    split_ifs with h₀₁ h₁₂ h₂₃
    · change (m + k.1) - k.1 = m; ring
    · change (m + k.2) - k.2 = m; ring
    · change (m + k.2) - k.2 = m; ring
    · tauto
  view_indist P hP s hs m₀ m₁ := by
    rw [Set.mem_singleton_iff.mp hP]
    rcases p4Access_not_authorized_cases s hs with h | h | h
    · refine viewDistOf_uniform_eq_of_equiv _ _ m₁ m₀ (Equiv.refl _) fun k i hi ↦ ?_
      have hi' := h hi
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi'
      rcases hi' with rfl | rfl <;> rfl
    · refine viewDistOf_uniform_eq_of_equiv _ _ m₁ m₀
        (Equiv.prodCongr (Equiv.refl _) (Equiv.addRight (m₀ - m₁))) fun k i hi ↦ ?_
      have hi' := h hi
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi'
      rcases hi' with rfl | rfl
      · rfl
      · change m₀ + k.2 = m₁ + (k.2 + (m₀ - m₁)); ring
    · refine viewDistOf_uniform_eq_of_equiv _ _ m₁ m₀
        (Equiv.prodCongr (Equiv.addRight (m₀ - m₁)) (Equiv.addRight (m₀ - m₁))) fun k i hi ↦ ?_
      have hi' := h hi
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi'
      rcases hi' with rfl | rfl
      · change (m₀ + k.1, m₀ + k.2) = (m₁ + (k.1 + (m₀ - m₁)), m₁ + (k.2 + (m₀ - m₁)))
        ext <;> ring
      · change m₀ + k.2 = m₁ + (k.2 + (m₀ - m₁)); ring

private lemma card_p4WitnessShare_one : Fintype.card (p4WitnessShare 1) = 4 := rfl

private lemma card_p4WitnessShare_two : Fintype.card (p4WitnessShare 2) = 2 := rfl

/-- **Non-vacuity of the entropic bridge and sharpness of the `P₄` bound**: the normalized entropy
profile `f` of the explicit scheme `p4WitnessScheme` with a uniform secret bit is a secret-sharing
polymatroid for `P₄`, `log 2 • f` is entropic, and `f {1} = 2`, `f {2} = 1`, so the
Capocelli–De Santis–Gargano–Vaccaro bound `3 ≤ f {1} + f {2}` is attained. -/
theorem exists_p4_isSecretSharingPolymatroid_sharp :
    ∃ f : Finset (Option (Fin 4)) → ℝ, IsSecretSharingPolymatroid p4Access f ∧
      PaperLib.InformationTheory.IsEntropicRank (fun T ↦ Real.log 2 * f T) ∧
      f {some 1} = 2 ∧ f {some 2} = 1 := by
  have hH : pmfShannonEntropyReal (PMF.uniformFintype (ZMod 2)) = Real.log 2 := by
    rw [pmfShannonEntropyReal_uniformFintype, ZMod.card]
    norm_num
  have hμ : 0 < pmfShannonEntropyReal (PMF.uniformFintype (ZMod 2)) := by
    rw [hH]; exact Real.log_pos one_lt_two
  obtain ⟨hf, hent, hb⟩ := isSecretSharingPolymatroid_of_accessScheme p4WitnessScheme
    (P := PMF.uniformFintype _) (Set.mem_singleton _) _ hμ
  refine ⟨_, hf, by simpa only [hH] using hent, ?_⟩
  have h1 := hb 1
  have h2 := hb 2
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  rw [hH] at h1 h2
  change _ ≤ Real.log (Fintype.card (p4WitnessShare 1)) / _ at h1
  change _ ≤ Real.log (Fintype.card (p4WitnessShare 2)) / _ at h2
  rw [card_p4WitnessShare_one, Nat.cast_ofNat, hlog4, mul_div_cancel_right₀ _ hl2.ne'] at h1
  rw [card_p4WitnessShare_two, Nat.cast_ofNat, div_self hl2.ne'] at h2
  have := (capocelli_p4_polymatroid_bound hf).2.1
  constructor <;> linarith

section CNFScheme

universe w

variable {Party G : Type w} [DecidableEq Party] [Fintype Party] (A : AccessStructure Party)
  [DecidablePred A.authorized] [AddCommGroup G]

/-- Additive-share value attached to the unauthorized coalition `U` in the CNF scheme: the key
value `k U`, except at the distinguished coalition `∅`, which absorbs `s - ∑_{V ≠ ∅} k V`. -/
private def cnfValue (hA : ¬ A.authorized ∅) (k : {U : Finset Party // ¬ A.authorized U} → G)
    (s : G) (U : {U : Finset Party // ¬ A.authorized U}) : G :=
  if U = ⟨∅, hA⟩ then s - ∑ V ∈ Finset.univ.erase ⟨∅, hA⟩, k V else k U

private lemma sum_cnfValue (hA : ¬ A.authorized ∅) (k : {U : Finset Party // ¬ A.authorized U} → G)
    (s : G) : ∑ U, cnfValue A hA k s U = s := by
  have hrest : ∀ U ∈ Finset.univ.erase (⟨∅, hA⟩ : {U // ¬ A.authorized U}),
      cnfValue A hA k s U = k U := fun U hU ↦ by simp [cnfValue, Finset.ne_of_mem_erase hU]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨∅, hA⟩ : {U // ¬ A.authorized U})),
    Finset.sum_congr rfl hrest]
  simp [cnfValue]

/-- The CNF (Ito–Saito–Nishizeki) secret-sharing scheme with secret group `G`: every unauthorized
coalition `U` receives an additive share `cnfValue … U` of the secret, which is given to all
parties outside `U`. -/
def cnfScheme [Fintype G] [Nonempty G] (hA : ¬ A.authorized ∅) :
    AccessScheme G ({U : Finset Party // ¬ A.authorized U} → G) Party
      (fun i ↦ {U : {U : Finset Party // ¬ A.authorized U} // i ∉ U.1} → G) where
  access := A
  sources := {PMF.uniformFintype _}
  share k s i U := cnfValue A hA k s U.1
  reconstruct X v := ∑ U : {U : Finset Party // ¬ A.authorized U},
    if h : ∃ i ∈ X, i ∉ U.1 then v ⟨h.choose, h.choose_spec.1⟩ ⟨U, h.choose_spec.2⟩ else 0
  correct k s X hX := by
    have hcov : ∀ U : {U : Finset Party // ¬ A.authorized U}, ∃ i ∈ X, i ∉ U.1 := by
      intro U
      by_contra h
      push Not at h
      exact U.2 (A.mono h hX)
    refine (Finset.sum_congr rfl fun U _ ↦ ?_).trans (sum_cnfValue A hA k s)
    simp [hcov U]
  view_indist P hP X hX m₀ m₁ := by
    rw [Set.mem_singleton_iff.mp hP]
    set UX : {U : Finset Party // ¬ A.authorized U} := ⟨X, hX⟩
    have hvis : ∀ i ∈ X, ∀ U : {U : Finset Party // ¬ A.authorized U}, i ∉ U.1 → U ≠ UX :=
      fun i hi U hiU hU ↦ hiU (hU ▸ hi)
    by_cases h0 : UX = ⟨∅, hA⟩
    · refine viewDistOf_uniform_eq_of_equiv _ _ m₁ m₀ (Equiv.refl _) fun k i hi ↦ ?_
      funext U
      have hU : U.1 ≠ ⟨∅, hA⟩ := h0 ▸ hvis i hi U.1 U.2
      simp [cnfValue, hU]
    · refine viewDistOf_uniform_eq_of_equiv _ _ m₁ m₀
        (Equiv.addRight (Pi.single UX (m₁ - m₀))) fun k i hi ↦ ?_
      funext U
      have hU : U.1 ≠ UX := hvis i hi U.1 U.2
      by_cases hU0 : U.1 = ⟨∅, hA⟩
      · have hmem : UX ∈ Finset.univ.erase (⟨∅, hA⟩ : {U // ¬ A.authorized U}) :=
          Finset.mem_erase.mpr ⟨h0, Finset.mem_univ _⟩
        simp only [cnfValue, hU0, ↓reduceIte, Equiv.coe_addRight, Pi.add_apply,
          Finset.sum_add_distrib, Finset.sum_pi_single', hmem]
        abel
      · simp [cnfValue, hU0, hU]

end CNFScheme

section CNFWitness

universe w

variable {Party : Type w} [DecidableEq Party] (A : AccessStructure Party)

/-- **CNF secret-sharing polymatroid** (Ito–Saito–Nishizeki): every access structure on finitely
many parties for which the empty coalition is unauthorized admits a secret-sharing polymatroid `f`
whose rescaling `log 2 • f` is entropic (the normalized entropy profile of `cnfScheme` with a
uniform secret bit). -/
theorem exists_isSecretSharingPolymatroid_isEntropicRank [Finite Party]
    (hA : ¬ A.authorized ∅) :
    ∃ f, IsSecretSharingPolymatroid A f ∧
      PaperLib.InformationTheory.IsEntropicRank (fun T ↦ Real.log 2 * f T) := by
  classical
  have := Fintype.ofFinite Party
  have hcard : Fintype.card (ULift.{w} (ZMod 2)) = 2 := by simp
  have hH : pmfShannonEntropyReal (PMF.uniformFintype (ULift.{w} (ZMod 2))) = Real.log 2 := by
    rw [pmfShannonEntropyReal_uniformFintype, hcard]
    norm_num
  have hμ : 0 < pmfShannonEntropyReal (PMF.uniformFintype (ULift.{w} (ZMod 2))) := by
    rw [hH]; exact Real.log_pos one_lt_two
  obtain ⟨hf, hent, -⟩ := isSecretSharingPolymatroid_of_accessScheme
    (cnfScheme (G := ULift.{w} (ZMod 2)) A hA) (P := PMF.uniformFintype _)
    (Set.mem_singleton _) _ hμ
  exact ⟨_, hf, by simpa only [hH] using hent⟩

/-- Every access structure on finitely many parties for which the empty coalition is unauthorized
admits a secret-sharing polymatroid. -/
theorem exists_isSecretSharingPolymatroid [Finite Party] (hA : ¬ A.authorized ∅) :
    ∃ f, IsSecretSharingPolymatroid A f :=
  (exists_isSecretSharingPolymatroid_isEntropicRank A hA).imp fun _ h ↦ h.1

end CNFWitness

/-- **Non-vacuity of Csirmaz's structure and the `k = 4` instance**: Csirmaz's access structure on
`N = 18` parties admits a secret-sharing polymatroid with entropic rescaling, and every
secret-sharing polymatroid for it has a main party with normalized share size at least `7 / 2`. -/
theorem csirmaz_four_witness :
    (∃ f, IsSecretSharingPolymatroid (csirmazAccess 4) f ∧
        PaperLib.InformationTheory.IsEntropicRank (fun T ↦ Real.log 2 * f T)) ∧
      ∀ f, IsSecretSharingPolymatroid (csirmazAccess 4) f →
        ∃ a : Fin 4, (7 / 2 : ℝ) ≤ f {some (Sum.inl a)} := by
  refine ⟨exists_isSecretSharingPolymatroid_isEntropicRank _ ?_, fun f hf ↦ ?_⟩
  · rintro (h | ⟨b, hb, -⟩)
    · simpa using h 0
    · simp at hb
  · obtain ⟨a, ha⟩ := csirmaz_polymatroid_max_bound 4 (by norm_num) hf
    exact ⟨a, by norm_num at ha; linarith⟩

end Witnesses

end

end

end PaperLib.InformationTheory.Cryptography.SecretSharing.ShareSizeBounds
