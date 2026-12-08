module

public import PaperLib.InformationTheory.Cryptography.SecretSharing.ShareSizeBounds

import PaperLib.InformationTheory.Entropy.PolymatroidCone.AlmostEntropic

/-!
# The Vámos Port: Shannon versus Zhang–Yeung Share-Size Bounds

Sparse paving rank functions `X ↦ min |X| k - [X ∈ H]` as polymatroid ranks, the Vámos matroid on
`Option (Fin 7)` and its port `vamosAccess` at `none`, and the separation between the Shannon
(polymatroid) share-size bound `1` and the non-Shannon Zhang–Yeung bound `10 / 9` for this port.

## Main definitions

- `sparsePavingRank`: the rank function `X ↦ min |X| k - [X ∈ H]` of a sparse paving matroid.
- `vamosHyperplanes`, `vamosRank`: the five circuit-hyperplanes and the rank function of the Vámos
  matroid on the four pairs `{none, some 0}`, `{some 1, some 2}`, `{some 3, some 4}`,
  `{some 5, some 6}` (the union of the last two pairs is not a circuit-hyperplane).
- `vamosAccess`: the port of the Vámos matroid at `none`, an access structure on `Fin 7`.

## Main results

- `isPolymatroidRank_sparsePavingRank`: sparse paving rank functions are polymatroid ranks.
- `zhangYeung_ineq_finset`: the Zhang–Yeung inequality for groups of variables.
- `vamos_shannon_polymatroid_eq_one`: the Vámos rank is a secret-sharing polymatroid for
  `vamosAccess` in which every party has rank `1`.
- `vamos_entropic_exists_ten_ninths_le`, `vamos_entropic_bound_ten_ninths`: every entropic
  (up to a positive scalar) secret-sharing polymatroid for `vamosAccess` gives some party a share
  of rank at least `10 / 9`. The proof is an explicit dual certificate of the linear program
  combining Shannon inequalities, the secret-sharing equalities, and five grouped Zhang–Yeung
  instances.
- `vamos_entropic_witness`: a joint non-vacuity witness, a secret-sharing polymatroid for
  `vamosAccess` whose rescaling by `log 2` is entropic.

## References

- P. Vámos, *The missing axiom of matroid theory is lost forever*, J. London Math. Soc. (2) 18
  (1978), 403–408, DOI: `10.1112/jlms/s2-18.3.403`.
- Z. Zhang and R. W. Yeung, *On characterization of entropy function via information inequalities*,
  IEEE Trans. Inform. Theory 44 (1998), 1440–1452, DOI: `10.1109/18.681320`.
- J. Martí-Farré and C. Padró, *On secret sharing schemes, matroids and polymatroids*, J. Math.
  Cryptol. 4 (2010), 95–120, DOI: `10.1515/jmc.2010.004`.
- A. Beimel, N. Livne, and C. Padró, *Matroids can be far from ideal secret sharing*, TCC 2008,
  LNCS 4948, 194–212, DOI: `10.1007/978-3-540-78524-8_12`.
- J. R. Metcalf-Burton, *Improved upper bounds for the information rates of the secret sharing
  schemes induced by the Vámos matroid*, Discrete Math. 311 (2011), 651–662,
  DOI: `10.1016/j.disc.2011.01.003`.
-/

namespace PaperLib.InformationTheory.Cryptography.SecretSharing.ShareSizeBounds

public section

noncomputable section

open Cslib.Crypto.Protocols.SecretSharing PaperLib.InformationTheory _root_.InformationTheory

section SparsePaving

variable {α : Type*} [DecidableEq α]

/-- Rank function `X ↦ min |X| k - [X ∈ H]` of the sparse paving matroid of rank `k` whose
circuit-hyperplanes are the members of `H`. -/
def sparsePavingRank (H : Finset (Finset α)) (k : ℕ) (X : Finset α) : ℕ :=
  min X.card k - if X ∈ H then 1 else 0

variable {H : Finset (Finset α)} {k : ℕ}

private lemma ite_mem_eq_of_card_eq {X Y : Finset α} (hXY : X ⊆ Y) (hc : X.card = Y.card) :
    (if X ∈ H then 1 else 0) = (if Y ∈ H then 1 else 0) := by
  rw [Finset.eq_of_subset_of_card_le hXY hc.ge]

private lemma ite_mem_card (hcard : ∀ X ∈ H, X.card = k) (X : Finset α) :
    (if X ∈ H then 1 else 0) = 1 → X.card = k := by
  split_ifs with h
  · exact fun _ ↦ hcard X h
  · simp

private lemma ite_mem_le_one (X : Finset α) : (if X ∈ H then 1 else 0) ≤ 1 := by
  split_ifs <;> simp

theorem sparsePavingRank_mono (hcard : ∀ X ∈ H, X.card = k) {X Y : Finset α} (hXY : X ⊆ Y) :
    sparsePavingRank H k X ≤ sparsePavingRank H k Y := by
  unfold sparsePavingRank
  have h1 := Finset.card_le_card hXY
  have h2 := ite_mem_eq_of_card_eq (H := H) hXY
  have h3 := ite_mem_card hcard X
  have h4 := ite_mem_card hcard Y
  have h5 := ite_mem_le_one (H := H) X
  have h6 := ite_mem_le_one (H := H) Y
  omega

theorem sparsePavingRank_submodular (hcard : ∀ X ∈ H, X.card = k)
    (hinter : ∀ X ∈ H, ∀ Y ∈ H, X ≠ Y → (X ∩ Y).card + 2 ≤ k) (S T : Finset α) :
    sparsePavingRank H k (S ∪ T) + sparsePavingRank H k (S ∩ T) ≤
      sparsePavingRank H k S + sparsePavingRank H k T := by
  unfold sparsePavingRank
  have hu := Finset.card_union_add_card_inter S T
  have hiS := ite_mem_eq_of_card_eq (H := H) (Finset.inter_subset_left (s₁ := S) (s₂ := T))
  have hiT := ite_mem_eq_of_card_eq (H := H) (Finset.inter_subset_right (s₁ := S) (s₂ := T))
  have huS := ite_mem_eq_of_card_eq (H := H) (Finset.subset_union_left (s₁ := S) (s₂ := T))
  have huT := ite_mem_eq_of_card_eq (H := H) (Finset.subset_union_right (s₁ := S) (s₂ := T))
  have c1 := Finset.card_le_card (Finset.inter_subset_left (s₁ := S) (s₂ := T))
  have c2 := Finset.card_le_card (Finset.inter_subset_right (s₁ := S) (s₂ := T))
  have kS := ite_mem_card hcard S
  have kT := ite_mem_card hcard T
  have kU := ite_mem_card hcard (S ∪ T)
  have kI := ite_mem_card hcard (S ∩ T)
  have l1 := ite_mem_le_one (H := H) S
  have l2 := ite_mem_le_one (H := H) T
  have l3 := ite_mem_le_one (H := H) (S ∪ T)
  have l4 := ite_mem_le_one (H := H) (S ∩ T)
  have hST : (if S ∈ H then 1 else 0) = 1 → (if T ∈ H then 1 else 0) = 1 →
      (S ∩ T).card + 2 ≤ k ∨ (S ∩ T).card = S.card := by
    intro h1 h2
    split_ifs at h1 h2 with hS hT
    by_cases hne : S = T
    · subst hne; simp
    · exact Or.inl (hinter S hS T hT hne)
  omega

/-- The unit-increase property of sparse paving ranks: adding one element raises the rank by at
most `1`. -/
theorem sparsePavingRank_insert_le (hcard : ∀ X ∈ H, X.card = k) (a : α) (X : Finset α) :
    sparsePavingRank H k (insert a X) ≤ sparsePavingRank H k X + 1 := by
  unfold sparsePavingRank
  have h1 := Finset.card_insert_le a X
  have h2 := Finset.card_le_card (Finset.subset_insert a X)
  have h3 := ite_mem_eq_of_card_eq (H := H) (Finset.subset_insert a X)
  have h4 := ite_mem_card hcard X
  have h5 := ite_mem_le_one (H := H) X
  have h6 := ite_mem_le_one (H := H) (insert a X)
  omega

/-- **Sparse paving rank functions are polymatroid ranks**: if every member of `H` has `k`
elements and distinct members of `H` share at most `k - 2` elements, then
`X ↦ min |X| k - [X ∈ H]` is a polymatroid rank function. -/
theorem isPolymatroidRank_sparsePavingRank (hcard : ∀ X ∈ H, X.card = k)
    (hinter : ∀ X ∈ H, ∀ Y ∈ H, X ≠ Y → (X ∩ Y).card + 2 ≤ k) :
    IsPolymatroidRank fun X ↦ (sparsePavingRank H k X : ℝ) := by
  refine ⟨by simp [sparsePavingRank], fun X Y hXY ↦ ?_, fun S T ↦ ?_⟩
  · beta_reduce; exact_mod_cast sparsePavingRank_mono hcard hXY
  · beta_reduce; exact_mod_cast sparsePavingRank_submodular hcard hinter S T

end SparsePaving

/-! ### The Zhang–Yeung inequality for groups of variables -/

/-- The **Zhang–Yeung inequality for grouped variables**: for an entropic rank function `h` and
finite sets of variables `A, B, X, Y`,
`2h(X) + 2h(Y) + h(A) + h(AB) + 4h(XYA) + h(XYB) ≤ 3h(XY) + 3h(XA) + 3h(YA) + h(XB) + h(YB)`. -/
theorem zhangYeung_ineq_finset {I : Type*} [DecidableEq I] {h : Finset I → ℝ}
    (hh : IsEntropicRank h) (A B X Y : Finset I) :
    2 * h X + 2 * h Y + h A + h (A ∪ B) + 4 * h (X ∪ Y ∪ A) + h (X ∪ Y ∪ B) ≤
      3 * h (X ∪ Y) + 3 * h (X ∪ A) + 3 * h (Y ∪ A) + h (X ∪ B) + h (Y ∪ B) := by
  have hzy := zhangYeung_ineq (hh.pullbackProfile ![A, B, X, Y]) 0 1 2 3
  simpa [pullbackProfile_apply, Finset.biUnion_insert, Finset.union_assoc] using hzy

/-! ### The Vámos matroid and its port -/

/-- The five circuit-hyperplanes of the Vámos matroid on `Option (Fin 7)`, built from the four
pairs `{none, some 0}`, `{some 1, some 2}`, `{some 3, some 4}`, `{some 5, some 6}`: all unions of
two pairs except `{some 3, some 4, some 5, some 6}`. -/
def vamosHyperplanes : Finset (Finset (Option (Fin 7))) :=
  {{none, some 0, some 1, some 2}, {none, some 0, some 3, some 4},
    {none, some 0, some 5, some 6}, {some 1, some 2, some 3, some 4},
    {some 1, some 2, some 5, some 6}}

/-- The rank function of the Vámos matroid: `X ↦ min |X| 4 - [X is a circuit-hyperplane]`. -/
def vamosRank (X : Finset (Option (Fin 7))) : ℕ :=
  sparsePavingRank vamosHyperplanes 4 X

private lemma vamosHyperplanes_card : ∀ X ∈ vamosHyperplanes, X.card = 4 := by decide +kernel

private lemma vamosHyperplanes_inter :
    ∀ X ∈ vamosHyperplanes, ∀ Y ∈ vamosHyperplanes, X ≠ Y → (X ∩ Y).card + 2 ≤ 4 := by
  decide +kernel

/-- The Vámos rank function is a polymatroid rank function. -/
theorem isPolymatroidRank_vamosRank : IsPolymatroidRank fun X ↦ (vamosRank X : ℝ) :=
  isPolymatroidRank_sparsePavingRank vamosHyperplanes_card vamosHyperplanes_inter

/-- The **Vámos access structure**: the port of the Vámos matroid at `none`, whose authorized
coalitions `X` are those whose closure contains `none`. -/
def vamosAccess : AccessStructure (Fin 7) where
  authorized X := vamosRank (insert none (X.image some)) = vamosRank (X.image some)
  mono X Y hXY hX := by
    have hXY' : X.image some ⊆ Y.image some := Finset.image_subset_image hXY
    have hnY : (none : Option (Fin 7)) ∉ Y.image some := by simp
    have hsub := sparsePavingRank_submodular vamosHyperplanes_card vamosHyperplanes_inter
      (insert none (X.image some)) (Y.image some)
    rw [Finset.insert_union, Finset.union_eq_right.mpr hXY', Finset.insert_inter_of_notMem hnY,
      Finset.inter_eq_left.mpr hXY'] at hsub
    have hmono := sparsePavingRank_mono vamosHyperplanes_card
      (Finset.subset_insert none (Y.image some))
    change vamosRank _ = vamosRank _
    change vamosRank _ = vamosRank _ at hX
    unfold vamosRank at hX ⊢
    omega

instance : DecidablePred vamosAccess.authorized := fun X ↦
  inferInstanceAs (Decidable (vamosRank (insert none (X.image some)) = vamosRank (X.image some)))

/-- The Vámos rank function is a secret-sharing polymatroid for `vamosAccess` in which every party
has rank `1`, so the Shannon (polymatroid) bound for the Vámos port is `1`. -/
theorem vamos_shannon_polymatroid_eq_one :
    ∃ f : Finset (Option (Fin 7)) → ℝ,
      IsSecretSharingPolymatroid vamosAccess f ∧ ∀ i, f {some i} = 1 := by
  refine ⟨fun X ↦ (vamosRank X : ℝ), ⟨isPolymatroidRank_vamosRank, ?_, fun X hX ↦ ?_,
    fun X hX ↦ ?_⟩, fun i ↦ ?_⟩
  · beta_reduce; exact_mod_cast (by decide +kernel : vamosRank {none} = 1)
  · exact congrArg (Nat.cast (R := ℝ)) hX
  · have h1 := sparsePavingRank_mono vamosHyperplanes_card
      (Finset.subset_insert none (X.image some))
    have h2 := sparsePavingRank_insert_le vamosHyperplanes_card none (X.image some)
    change ¬ vamosRank _ = vamosRank _ at hX
    unfold vamosRank at hX
    change ((sparsePavingRank _ _ _ : ℕ) : ℝ) = ((sparsePavingRank _ _ _ : ℕ) : ℝ) + 1
    exact_mod_cast (by omega)
  · exact congrArg (Nat.cast (R := ℝ))
      ((by decide +kernel : ∀ i : Fin 7, vamosRank {some i} = 1) i) |>.trans Nat.cast_one

/-! ### The Zhang–Yeung `10 / 9` bound for the Vámos port -/

section Bitmask

/-- Bit index of an element of `Option (Fin 7)`: `none ↦ 0`, `some i ↦ i + 1`. -/
private def maskIdx : Option (Fin 7) → ℕ
  | none => 0
  | some i => i.val + 1

/-- The subset of `Option (Fin 7)` encoded by the bitmask `m`. -/
private def maskSet (m : ℕ) : Finset (Option (Fin 7)) :=
  Finset.univ.filter fun o ↦ m.testBit (maskIdx o)

/-- The party coalition encoded by the bits `1, …, 7` of `m`. -/
private def partySet (m : ℕ) : Finset (Fin 7) :=
  Finset.univ.filter fun i ↦ m.testBit (i.val + 1)

private lemma mem_maskSet {m : ℕ} {o : Option (Fin 7)} :
    o ∈ maskSet m ↔ m.testBit (maskIdx o) := by
  simp [maskSet]

private lemma maskSet_or (a b : ℕ) : maskSet (a ||| b) = maskSet a ∪ maskSet b := by
  ext o; simp [mem_maskSet, Nat.testBit_or]

private lemma maskSet_and (a b : ℕ) : maskSet (a &&& b) = maskSet a ∩ maskSet b := by
  ext o; simp [mem_maskSet, Nat.testBit_and]

private lemma maskSet_eq_image (m : ℕ) (hm : m % 2 = 0) :
    maskSet m = (partySet m).image some := by
  ext o
  cases o with
  | none => simp [mem_maskSet, maskIdx, Nat.testBit_zero, hm]
  | some i => simp [mem_maskSet, maskIdx, partySet]

private lemma maskSet_or_one (m : ℕ) (hm : m % 2 = 0) :
    maskSet (m ||| 1) = insert none ((partySet m).image some) := by
  rw [maskSet_or, maskSet_eq_image m hm, show maskSet 1 = {none} by decide, Finset.union_comm,
    Finset.insert_eq]

end Bitmask

/-- **Zhang–Yeung bound for the Vámos port**: every entropic (up to a positive scalar)
secret-sharing polymatroid for the Vámos access structure gives some party a share of rank at least
`10 / 9`. -/
theorem vamos_entropic_exists_ten_ninths_le {f : Finset (Option (Fin 7)) → ℝ}
    (hf : IsSecretSharingPolymatroid vamosAccess f) {c : ℝ} (hc : 0 < c)
    (hent : IsEntropicRank fun T ↦ c * f T) : ∃ i, 10 / 9 ≤ f {some i} := by
  by_contra hne
  push Not at hne
  have hP := hf.isPolymatroidRank
  have hsub (a b : ℕ) :
      f (maskSet (a ||| b)) + f (maskSet (a &&& b)) ≤ f (maskSet a) + f (maskSet b) := by
    rw [maskSet_or, maskSet_and]; exact hP.submodular _ _
  have hmono (a b : ℕ) (hab : a &&& b = a) : f (maskSet a) ≤ f (maskSet b) := by
    apply hP.mono; rw [← hab, maskSet_and]; exact Finset.inter_subset_right
  have hA (m : ℕ) (hm : m % 2 = 0) (hX : vamosAccess.authorized (partySet m)) :
      f (maskSet (m ||| 1)) = f (maskSet m) := by
    rw [maskSet_or_one m hm, maskSet_eq_image m hm]
    exact hf.map_insert_none_of_authorized hX
  have hU (m : ℕ) (hm : m % 2 = 0) (hX : ¬ vamosAccess.authorized (partySet m)) :
      f (maskSet (m ||| 1)) = f (maskSet m) + 1 := by
    rw [maskSet_or_one m hm, maskSet_eq_image m hm]
    exact hf.map_insert_none_of_not_authorized hX
  have hzy (a b x y : ℕ) :
      2 * f (maskSet x) + 2 * f (maskSet y) + f (maskSet a) + f (maskSet (a ||| b)) +
          4 * f (maskSet (x ||| y ||| a)) + f (maskSet (x ||| y ||| b)) ≤
        3 * f (maskSet (x ||| y)) + 3 * f (maskSet (x ||| a)) + 3 * f (maskSet (y ||| a)) +
          f (maskSet (x ||| b)) + f (maskSet (y ||| b)) := by
    have h := zhangYeung_ineq_finset hent (maskSet a) (maskSet b) (maskSet x) (maskSet y)
    simp only [maskSet_or] at h ⊢
    refine le_of_mul_le_mul_left ?_ hc
    linear_combination h
  have ht (m : ℕ) (i : Fin 7) (hm : maskSet m = {some i}) : f (maskSet m) < 10 / 9 := by
    rw [hm]; exact hne i
  have h0 : f (maskSet 0) = 0 := by
    rw [show maskSet 0 = ∅ by decide]; exact hP.map_empty
  have ht0 := ht 2 0 (by decide)
  have ht2 := ht 8 2 (by decide)
  have ht3 := ht 16 3 (by decide)
  have ht4 := ht 32 4 (by decide)
  have ht5 := ht 64 5 (by decide)
  have ht6 := ht 128 6 (by decide)
  have := hmono 253 255 (by decide)
  have := hmono 247 255 (by decide)
  have := hmono 239 255 (by decide)
  have := hmono 223 255 (by decide)
  have := hmono 191 255 (by decide)
  have := hmono 127 255 (by decide)
  have := hsub 2 4
  have := hsub 2 8
  have := hsub 2 16
  have := hsub 227 241
  have := hsub 239 253
  have := hsub 2 32
  have := hsub 207 237
  have := hsub 215 245
  have := hsub 2 64
  have := hsub 63 125
  have := hsub 179 241
  have := hsub 2 128
  have := hsub 119 245
  have := hsub 127 253
  have := hsub 4 8
  have := hsub 231 243
  have := hsub 213 241
  have := hsub 183 243
  have := hsub 52 176
  have := hsub 117 241
  have := hsub 47 55
  have := hsub 207 215
  have := hsub 207 231
  have := hsub 223 247
  have := hsub 191 247
  have := hsub 60 180
  have := hsub 127 247
  have := hsub 191 239
  have := hsub 63 175
  have := hsub 38 70
  have := hsub 103 199
  have := hsub 64 128
  have := hsub 119 183
  have := hsub 125 189
  have := hzy 2 48 64 128
  have := hzy 2 192 16 32
  have := hzy 4 1 2 8
  have := hzy 8 1 2 4
  have := hzy 192 48 3 12
  have := hU 2 (by decide) (by decide)
  have := hU 6 (by decide) (by decide)
  have := hU 10 (by decide) (by decide)
  have := hA 14 (by decide) (by decide)
  have := hU 38 (by decide) (by decide)
  have := hA 50 (by decide) (by decide)
  have := hU 60 (by decide) (by decide)
  have := hU 70 (by decide) (by decide)
  have := hA 102 (by decide) (by decide)
  have := hU 112 (by decide) (by decide)
  have := hU 176 (by decide) (by decide)
  have := hA 188 (by decide) (by decide)
  have := hA 194 (by decide) (by decide)
  have := hU 204 (by decide) (by decide)
  have := hU 208 (by decide) (by decide)
  have := hU 224 (by decide) (by decide)
  have := hA 240 (by decide) (by decide)
  simp only [Nat.reduceOr, Nat.reduceAnd] at *
  linarith

/-- **Zhang–Yeung bound for the Vámos port**, supremum form: `10 / 9 ≤ ⨆ i, f {some i}` for every
entropic (up to a positive scalar) secret-sharing polymatroid for the Vámos access structure. -/
theorem vamos_entropic_bound_ten_ninths {f : Finset (Option (Fin 7)) → ℝ}
    (hf : IsSecretSharingPolymatroid vamosAccess f) {c : ℝ} (hc : 0 < c)
    (hent : IsEntropicRank fun T ↦ c * f T) : 10 / 9 ≤ ⨆ i, f {some i} := by
  obtain ⟨i, hi⟩ := vamos_entropic_exists_ten_ninths_le hf hc hent
  exact hi.trans (le_ciSup (f := fun i ↦ f {some i}) (Set.finite_range _).bddAbove i)

/-- **Non-vacuity of the entropic Vámos bound**: there is a secret-sharing polymatroid for the Vámos
access structure whose rescaling by `log 2` is entropic (the normalized entropy profile of a
perfect scheme), and it satisfies the `10 / 9` share-size bound. -/
theorem vamos_entropic_witness :
    ∃ f : Finset (Option (Fin 7)) → ℝ, IsSecretSharingPolymatroid vamosAccess f ∧
      IsEntropicRank (fun T ↦ Real.log 2 * f T) ∧ 10 / 9 ≤ ⨆ i, f {some i} := by
  obtain ⟨f, hf, hent⟩ :=
    exists_isSecretSharingPolymatroid_isEntropicRank (A := vamosAccess) (by decide)
  exact ⟨f, hf, hent, vamos_entropic_bound_ten_ninths hf (Real.log_pos one_lt_two) hent⟩

end

end

end PaperLib.InformationTheory.Cryptography.SecretSharing.ShareSizeBounds
