module

public import Mathlib.InformationTheory.Hamming
public import TauCeti.InformationTheory.Coding.Binary.Golay.Basic
public import TauCeti.InformationTheory.Coding.Equivalence
public import TauCeti.InformationTheory.Coding.EuclideanDual
public import TauCeti.InformationTheory.Coding.Hexacode.Basic
public import TauCeti.InformationTheory.Coding.TernaryGolay

import Mathlib.Data.Finset.Powerset
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import TauCeti.FieldTheory.Finite.Four
import TauCeti.GroupTheory.SpecificGroups.CFSG.Sporadic.Mathieu.TwentyFour.Golay
import TauCeti.InformationTheory.Coding.InformationSet
import TauCeti.InformationTheory.Coding.Reindex
import TauCeti.InformationTheory.Coding.Weight.Divisibility

/-!
# Uniqueness of the Hexacode and the Extended Binary and Ternary Golay Codes

This module proves, under standard Lean axioms, the uniqueness up to equivalence of the three
exceptional codes used in Niemeier's classification of even unimodular rank-24 lattices and
Conway's characterization of the Leech lattice:
- `PaperLib.CodingTheory.exists_equiv_hexacode_of_card_64_minDist_four`: additive Hexacode
  uniqueness over any field `F` of order `4`;
- `PaperLib.CodingTheory.exists_perm_eq_binaryGolay_of_doublyEven_minDist_eight` and
  `PaperLib.CodingTheory.isPermutationEquivalent_binaryGolay_of_doublyEven_minDist_eight`: extended
  binary Golay `[24, 12, 8]` uniqueness via the Curtis–Conway MOG;
- `PaperLib.CodingTheory.exists_perm_aut_binaryGolay_apply`: transitivity of
  `Aut(BinaryGolay.code)` on `Fin 24`;
- `PaperLib.CodingTheory.exists_signedPerm_eq_ternaryGolay_of_selfOrthogonal_minDist_six`: extended
  ternary Golay `[12, 6, 6]` uniqueness via Pless's systematic-form proof.
-/

public section

namespace PaperLib.CodingTheory

open TauCeti

/-! ### Part 1: Additive Hexacode Uniqueness -/

section Hexacode

variable {F : Type*} [Field F]

private lemma add_self_eq_zero_of_four (hF : Nat.card F = 4) (x : F) : x + x = 0 := by
  have h2 : (2 : F) = 0 := TauCeti.two_eq_zero_of_natCard_eq_four hF; linear_combination x * h2
private lemma add_eq_zero_iff_of_four (hF : Nat.card F = 4) (x y : F) : x + y = 0 ↔ x = y :=
  ⟨fun h ↦ by
    calc x = (x + y) + y := by rw [add_assoc, add_self_eq_zero_of_four hF y, add_zero]
      _ = y := by rw [h, zero_add], fun h ↦ h ▸ add_self_eq_zero_of_four hF x⟩
private lemma four_cases [Finite F] (hF : Nat.card F = 4) {ω : F} (hω : ω ^ 2 + ω + 1 = 0)
    (x : F) : x = 0 ∨ x = 1 ∨ x = ω ∨ x = ω ^ 2 := by
  classical
  have : Fintype F := Fintype.ofFinite F
  have hx : x ∈ (Finset.univ : Finset F) := Finset.mem_univ x
  rw [TauCeti.univ_eq_zero_one_root_sq hF hω] at hx
  simpa [Finset.mem_insert, Finset.mem_singleton] using hx
private lemma fixed_point_free_addEquiv_eq_mul [Finite F] (hF : Nat.card F = 4) {ω : F}
    (hω : ω ^ 2 + ω + 1 = 0) (α : F ≃+ F) (hfp : ∀ x : F, x ≠ 0 → α x ≠ x) :
    (∀ x : F, α x = ω * x) ∨ (∀ x : F, α x = ω ^ 2 * x) := by
  have h2 : (2 : F) = 0 := TauCeti.two_eq_zero_of_natCard_eq_four hF
  obtain ⟨hω0, hω1⟩ := (TauCeti.sq_add_self_add_one_eq_zero_iff_of_natCard_eq_four hF).mp hω
  have h1ω : 1 + ω = ω ^ 2 := (add_eq_zero_iff_of_four hF _ _).mp (by linear_combination hω)
  have hω3 : ω ^ 3 = 1 := TauCeti.pow_three_eq_one_of_sq_add_self_add_one_eq_zero hω
  have hα0 : ∀ x : F, x ≠ 0 → α x ≠ 0 := fun x hx h ↦ hx (α.injective (h.trans (map_zero α).symm))
  have hαω2 : α (ω ^ 2) = α 1 + α ω := by rw [← h1ω, map_add]
  rcases four_cases hF hω (α 1) with h | h | h | h
  · exact absurd h (hα0 1 one_ne_zero)
  · exact absurd h (hfp 1 one_ne_zero)
  · left
    have hαω : α ω = ω ^ 2 := by
      rcases four_cases hF hω (α ω) with h' | h' | h' | h'
      · exact absurd h' (hα0 ω hω0)
      · exact absurd (by rw [hαω2, h, h', add_comm, h1ω]) (hfp (ω ^ 2) (pow_ne_zero 2 hω0))
      · exact absurd h' (hfp ω hω0)
      · exact h'
    intro x; rcases four_cases hF hω x with rfl | rfl | rfl | rfl
    · simp
    · simp [h]
    · rw [hαω, sq]
    · rw [hαω2, h, hαω]; linear_combination hω - hω3 - h2
  · right
    have hαω : α ω = 1 := by
      rcases four_cases hF hω (α ω) with h' | h' | h' | h'
      · exact absurd h' (hα0 ω hω0)
      · exact h'
      · exact absurd h' (hfp ω hω0)
      · exact absurd (α.injective (h'.trans h.symm)) hω1
    intro x; rcases four_cases hF hω x with rfl | rfl | rfl | rfl
    · simp
    · simp [h]
    · rw [hαω]; linear_combination -hω3
    · rw [hαω2, h, hαω]; linear_combination hω - ω * hω3 - ω * h2
private def mulAddEquivOfNeZero {a : F} (ha : a ≠ 0) : F ≃+ F where
  toFun x := a * x; invFun x := a⁻¹ * x
  left_inv x := by simp [inv_mul_cancel_left₀ ha]
  right_inv x := by simp [mul_inv_cancel_left₀ ha]
  map_add' := mul_add a
private lemma hammingNorm_le_three_of_vanish [DecidableEq F] {w : Fin 6 → F}
    {a b c : Fin 6} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : w a = 0) (hb : w b = 0) (hc : w c = 0) : hammingNorm w ≤ 3 := by
  have hle := Finset.card_le_card (show Finset.univ.filter (fun i : Fin 6 ↦ w i ≠ 0) ⊆
      Finset.univ \ {a, b, c} from fun i hi ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, not_or]
    exact ⟨fun h ↦ hi (h ▸ ha), fun h ↦ hi (h ▸ hb), fun h ↦ hi (h ▸ hc)⟩)
  rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
    Finset.card_insert_of_notMem (by simp [hab, hac]),
    Finset.card_insert_of_notMem (by simpa using hbc), Finset.card_singleton] at hle
  simpa [hammingNorm] using hle

/-- Every additive subgroup of `Fin 6 → F` over a field `F` of cardinality `4` with cardinality
`64` and minimum Hamming weight at least `4` is equivalent to `TauCeti.Hexacode.code ω` under
coordinate-wise additive automorphisms and a coordinate permutation. -/
theorem exists_equiv_hexacode_of_card_64_minDist_four
    [Finite F] [DecidableEq F] (hF : Nat.card F = 4) {ω : F} (hω : ω ^ 2 + ω + 1 = 0)
    (H : AddSubgroup (Fin 6 → F)) (hcard : Nat.card H = 64)
    (hmin : ∀ w ∈ H, w ≠ 0 → 4 ≤ hammingNorm w) :
    ∃ (e : Fin 6 → (F ≃+ F)) (σ : Equiv.Perm (Fin 6)),
      ∀ w : Fin 6 → F, w ∈ H ↔ (fun j ↦ e j (w (σ j))) ∈ TauCeti.Hexacode.code ω := by
  have : Fintype F := Fintype.ofFinite F
  have hF_card : Fintype.card F = 4 := by rwa [← Nat.card_eq_fintype_card]
  have hω0 : ω ≠ 0 := ((TauCeti.sq_add_self_add_one_eq_zero_iff_of_natCard_eq_four hF).mp hω).1
  have hω20 : ω ^ 2 ≠ 0 := pow_ne_zero 2 hω0
  have hω3 : ω ^ 3 = 1 := TauCeti.pow_three_eq_one_of_sq_add_self_add_one_eq_zero hω
  let proj : H →+ (Fin 3 → F) :=
    { toFun := fun w i ↦ w.1 (i.castAdd 3), map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
  have hproj_bij : Function.Bijective proj := by
    have : Fintype H := Fintype.ofFinite H
    have hHcard : Fintype.card H = 64 := by rwa [← Nat.card_eq_fintype_card]
    refine (Fintype.bijective_iff_injective_and_card proj).mpr ⟨fun w₁ w₂ h ↦ ?_,
      by simp [hHcard, hF_card]⟩
    ext j
    have hle := hammingNorm_le_three_of_vanish (w := w₁.1 - w₂.1) (a := 0) (b := 1) (c := 2)
      (by decide) (by decide) (by decide) (sub_eq_zero.mpr (congrFun h 0))
      (sub_eq_zero.mpr (congrFun h 1)) (sub_eq_zero.mpr (congrFun h 2))
    exact sub_eq_zero.mp (congrFun (by_contra fun hne ↦ by
      have := hmin _ (H.sub_mem w₁.2 w₂.2) hne; omega) j)
  let enc : (Fin 3 → F) ≃+ H := (AddEquiv.ofBijective proj hproj_bij).symm
  have henc_head : ∀ (x : Fin 3 → F) (i : Fin 3), (enc x).1 (i.castAdd 3) = x i := fun x i ↦
    congrFun ((AddEquiv.ofBijective proj hproj_bij).apply_symm_apply x) i
  have hmem_iff : ∀ w : Fin 6 → F, w ∈ H ↔ w = (enc (fun i : Fin 3 ↦ w (i.castAdd 3))).1 :=
    fun w ↦ ⟨fun hw ↦ congrArg Subtype.val
      ((AddEquiv.ofBijective proj hproj_bij).symm_apply_apply ⟨w, hw⟩).symm,
        fun hw ↦ hw ▸ (enc _).2⟩
  let mkCoordHom (i : Fin 3) (k : Fin 6) : F →+ F :=
    { toFun := fun a ↦ (enc (Pi.single i a)).1 k, map_zero' := by simp
      map_add' := fun a b ↦ by rw [Pi.single_add, map_add]; rfl }
  have hcoord_bij : ∀ (i : Fin 3) (k : Fin 6), 3 ≤ k.val → Function.Bijective (mkCoordHom i k) :=
    fun i k hk ↦ (Finite.injective_iff_bijective).mp fun a b hab ↦ by
      have hsub : mkCoordHom i k (a - b) = 0 := by rw [map_sub, hab, sub_self]
      by_contra hne
      have hw_ne : (enc (Pi.single i (a - b))).1 ≠ 0 := fun hz ↦ sub_ne_zero.mpr hne <| by
        have := henc_head (Pi.single i (a - b)) i
        rw [hz, Pi.zero_apply, Pi.single_eq_same] at this; exact this.symm
      obtain ⟨j₁, j₂, hj₁, hj₂, hj12⟩ : ∃ j₁ j₂ : Fin 3, j₁ ≠ i ∧ j₂ ≠ i ∧ j₁ ≠ j₂ :=
        ⟨i + 1, i + 2, (show ∀ x : Fin 3, x + 1 ≠ x ∧ x + 2 ≠ x ∧ x + 1 ≠ x + 2 by decide) i⟩
      have hle := hammingNorm_le_three_of_vanish (w := (enc (Pi.single i (a - b)) : Fin 6 → F))
        (fun h ↦ hj12 (Fin.castAdd_injective 3 3 h))
        (fun h ↦ by have := congrArg Fin.val h; simp at this; omega)
        (fun h ↦ by have := congrArg Fin.val h; simp at this; omega)
        (by rw [henc_head, Pi.single_eq_of_ne hj₁]) (by rw [henc_head, Pi.single_eq_of_ne hj₂]) hsub
      have := hmin _ (enc _).2 hw_ne; omega
  let f (i : Fin 3) (k : Fin 6) (hk : 3 ≤ k.val) : F ≃+ F :=
    AddEquiv.ofBijective (mkCoordHom i k) (hcoord_bij i k hk)
  have henc_apply : ∀ (x : Fin 3 → F) (k : Fin 6) (hk : 3 ≤ k.val),
      (enc x).1 k = f 0 k hk (x 0) + f 1 k hk (x 1) + f 2 k hk (x 2) := fun x k hk ↦ by
    have hx : x = Pi.single 0 (x 0) + Pi.single 1 (x 1) + Pi.single 2 (x 2) := by
      ext i; fin_cases i <;> simp
    conv_lhs => rw [hx, map_add, map_add]
    rfl
  let φ₃ := f 0 3 (by decide); let φ₄ := f 0 4 (by decide); let φ₅ := f 0 5 (by decide)
  let ψ₃ := f 1 3 (by decide); let ψ₄ := f 1 4 (by decide); let ψ₅ := f 1 5 (by decide)
  let χ₃ := f 2 3 (by decide); let χ₄ := f 2 4 (by decide); let χ₅ := f 2 5 (by decide)
  let eNorm : Fin 6 → (F ≃+ F) :=
    ![AddEquiv.refl F, ψ₃.trans φ₃.symm, χ₃.trans φ₃.symm, φ₃.symm, φ₄.symm, φ₅.symm]
  let α₄ : F ≃+ F := φ₃.trans (ψ₃.symm.trans (ψ₄.trans φ₄.symm))
  let α₅ : F ≃+ F := φ₃.trans (ψ₃.symm.trans (ψ₅.trans φ₅.symm))
  let β₄ : F ≃+ F := φ₃.trans (χ₃.symm.trans (χ₄.trans φ₄.symm))
  let β₅ : F ≃+ F := φ₃.trans (χ₃.symm.trans (χ₅.trans φ₅.symm))
  have hnorm_mem : ∀ u : Fin 6 → F,
      (fun j ↦ (eNorm j).symm (u j)) ∈ H ↔
        u 3 = u 0 + u 1 + u 2 ∧ u 4 = u 0 + α₄ (u 1) + β₄ (u 2) ∧
        u 5 = u 0 + α₅ (u 1) + β₅ (u 2) := fun u ↦ by
    rw [hmem_iff]
    let x : Fin 3 → F := fun i ↦ (eNorm (i.castAdd 3)).symm (u (i.castAdd 3))
    have hx : x 0 = u 0 ∧ x 1 = ψ₃.symm (φ₃ (u 1)) ∧ x 2 = χ₃.symm (φ₃ (u 2)) := ⟨rfl, rfl, rfl⟩
    refine ⟨fun h ↦ ?_, fun ⟨h3, h4, h5⟩ ↦ ?_⟩
    · have h3 := congrFun h 3; have h4 := congrFun h 4; have h5 := congrFun h 5
      rw [henc_apply x 3 (by decide)] at h3; rw [henc_apply x 4 (by decide)] at h4
      rw [henc_apply x 5 (by decide)] at h5
      exact ⟨by simpa [eNorm, φ₃, ψ₃, χ₃, hx] using congrArg φ₃.symm h3,
        by simpa [eNorm, α₄, β₄, φ₄, ψ₄, χ₄, hx] using congrArg φ₄.symm h4,
        by simpa [eNorm, α₅, β₅, φ₅, ψ₅, χ₅, hx] using congrArg φ₅.symm h5⟩
    · ext j; fin_cases j
      · exact (henc_head x 0).symm
      · exact (henc_head x 1).symm
      · exact (henc_head x 2).symm
      · change (eNorm 3).symm (u 3) = (enc x).1 3; rw [henc_apply x 3 (by decide)]
        simpa [eNorm, φ₃, ψ₃, χ₃, hx] using congrArg φ₃ h3
      · change (eNorm 4).symm (u 4) = (enc x).1 4; rw [henc_apply x 4 (by decide)]
        simpa [eNorm, α₄, β₄, φ₄, ψ₄, χ₄, hx] using congrArg φ₄ h4
      · change (eNorm 5).symm (u 5) = (enc x).1 5; rw [henc_apply x 5 (by decide)]
        simpa [eNorm, α₅, β₅, φ₅, ψ₅, χ₅, hx] using congrArg φ₅ h5
  have hvan : ∀ (u : Fin 6 → F) (a b c : Fin 6), a ≠ b → a ≠ c → b ≠ c →
      u a = 0 → u b = 0 → u c = 0 → u 3 = u 0 + u 1 + u 2 →
      u 4 = u 0 + α₄ (u 1) + β₄ (u 2) → u 5 = u 0 + α₅ (u 1) + β₅ (u 2) → u ≠ 0 → False :=
    fun u a b c hab hac hbc ha hb hc h3 h4 h5 hu0 ↦ by
      have hle := hammingNorm_le_three_of_vanish hab hac hbc ha hb hc
      have hge := hmin _ ((hnorm_mem u).mpr ⟨h3, h4, h5⟩) fun hz ↦ hu0 <| funext fun j ↦ by
        simpa using congrArg (eNorm j) (congrFun hz j)
      have hnorm_eq : hammingNorm (fun j ↦ (eNorm j).symm (u j)) = hammingNorm u := by
        simp only [hammingNorm]; congr 1; ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq]
        exact ⟨fun h hw ↦ h (by rw [hw, map_zero]),
          fun hw h ↦ hw ((eNorm j).symm.injective (h.trans (map_zero _).symm))⟩
      rw [hnorm_eq] at hge; omega
  have ha2 := add_self_eq_zero_of_four hF
  have hα₄_fp : ∀ a : F, a ≠ 0 → α₄ a ≠ a := fun a ha heq ↦
    hvan ![a, a, 0, 0, 0, a + α₅ a] 2 3 4 (by decide) (by decide) (by decide) rfl rfl rfl
      (by simp [ha2]) (by simp [heq, ha2]) (by simp) (fun hz ↦ ha (congrFun hz 0))
  have hα₅_fp : ∀ a : F, a ≠ 0 → α₅ a ≠ a := fun a ha heq ↦
    hvan ![a, a, 0, 0, a + α₄ a, 0] 2 3 5 (by decide) (by decide) (by decide) rfl rfl rfl
      (by simp [ha2]) (by simp) (by simp [heq, ha2]) (fun hz ↦ ha (congrFun hz 0))
  have hβ₄_fp : ∀ a : F, a ≠ 0 → β₄ a ≠ a := fun a ha heq ↦
    hvan ![a, 0, a, 0, 0, a + β₅ a] 1 3 4 (by decide) (by decide) (by decide) rfl rfl rfl
      (by simp [ha2]) (by simp [heq, ha2]) (by simp) (fun hz ↦ ha (congrFun hz 0))
  have hβ₅_fp : ∀ a : F, a ≠ 0 → β₅ a ≠ a := fun a ha heq ↦
    hvan ![a, 0, a, 0, a + β₄ a, 0] 1 3 5 (by decide) (by decide) (by decide) rfl rfl rfl
      (by simp [ha2]) (by simp) (by simp [heq, ha2]) (fun hz ↦ ha (congrFun hz 0))
  have hα45 : α₄ 1 ≠ α₅ 1 := fun heq ↦
    hvan ![α₄ 1, 1, 0, α₄ 1 + 1, 0, 0] 2 4 5 (by decide) (by decide) (by decide) rfl rfl rfl
      (by simp) (by simp [ha2]) (by simp [heq, ha2]) (fun hz ↦ one_ne_zero (congrFun hz 1))
  have hβ45 : β₄ 1 ≠ β₅ 1 := fun heq ↦
    hvan ![β₄ 1, 0, 1, β₄ 1 + 1, 0, 0] 1 4 5 (by decide) (by decide) (by decide) rfl rfl rfl
      (by simp) (by simp [ha2]) (by simp [heq, ha2]) (fun hz ↦ one_ne_zero (congrFun hz 2))
  have hαβ4 : α₄ 1 ≠ β₄ 1 := fun heq ↦
    hvan ![0, 1, 1, 0, 0, α₅ 1 + β₅ 1] 0 3 4 (by decide) (by decide) (by decide) rfl rfl rfl
      (by simp [ha2]) (by simp [heq, ha2]) (by simp) (fun hz ↦ one_ne_zero (congrFun hz 1))
  let sMul : Fin 6 → (F ≃+ F) :=
    ![AddEquiv.refl F, mulAddEquivOfNeZero hω20, mulAddEquivOfNeZero hω20,
      AddEquiv.refl F, mulAddEquivOfNeZero hω0, mulAddEquivOfNeZero hω0]
  have hhex_iff : ∀ u₀ u₁ u₂ u₃ u₄ u₅ : F,
      (u₃ = u₀ + u₁ + u₂ ∧ u₄ = u₀ + ω * u₁ + ω ^ 2 * u₂ ∧ u₅ = u₀ + ω ^ 2 * u₁ + ω * u₂) ↔
      (u₃ = u₀ + ω * (ω ^ 2 * u₁) + ω * (ω ^ 2 * u₂) ∧
        ω * u₄ = ω * u₀ + ω ^ 2 * u₁ + ω * (ω ^ 2 * u₂) ∧
        ω * u₅ = ω * u₀ + ω * (ω ^ 2 * u₁) + ω ^ 2 * u₂) := fun u₀ u₁ u₂ u₃ u₄ u₅ ↦
    ⟨fun ⟨h3, h4, h5⟩ ↦
      ⟨by rw [h3]; linear_combination -u₁ * hω3 - u₂ * hω3, by rw [h4]; ring, by rw [h5]; ring⟩,
     fun ⟨h3, h4, h5⟩ ↦ ⟨by linear_combination h3 + u₁ * hω3 + u₂ * hω3,
       mul_left_cancel₀ hω0 (by linear_combination h4),
       mul_left_cancel₀ hω0 (by linear_combination h5)⟩⟩
  have hcases :
      ((∀ x, α₄ x = ω * x) ∧ (∀ x, α₅ x = ω ^ 2 * x) ∧
        (∀ x, β₄ x = ω ^ 2 * x) ∧ (∀ x, β₅ x = ω * x)) ∨
      ((∀ x, α₄ x = ω ^ 2 * x) ∧ (∀ x, α₅ x = ω * x) ∧
        (∀ x, β₄ x = ω * x) ∧ (∀ x, β₅ x = ω ^ 2 * x)) := by
    rcases fixed_point_free_addEquiv_eq_mul hF hω α₄ hα₄_fp with hα₄ | hα₄ <;>
      rcases fixed_point_free_addEquiv_eq_mul hF hω α₅ hα₅_fp with hα₅ | hα₅ <;>
      rcases fixed_point_free_addEquiv_eq_mul hF hω β₄ hβ₄_fp with hβ₄ | hβ₄ <;>
      rcases fixed_point_free_addEquiv_eq_mul hF hω β₅ hβ₅_fp with hβ₅ | hβ₅
    all_goals first
      | exact Or.inl ⟨hα₄, hα₅, hβ₄, hβ₅⟩ | exact Or.inr ⟨hα₄, hα₅, hβ₄, hβ₅⟩
      | exact absurd ((hα₄ 1).trans (hα₅ 1).symm) hα45
      | exact absurd ((hβ₄ 1).trans (hβ₅ 1).symm) hβ45
      | exact absurd ((hα₄ 1).trans (hβ₄ 1).symm) hαβ4
  rcases hcases with ⟨hα₄, hα₅, hβ₄, hβ₅⟩ | ⟨hα₄, hα₅, hβ₄, hβ₅⟩
  · refine ⟨fun j ↦ (eNorm j).trans (sMul j), 1, fun w ↦ ?_⟩
    let u : Fin 6 → F := fun j ↦ eNorm j (w j)
    rw [show w = fun j ↦ (eNorm j).symm (u j) from funext fun j ↦ by simp [u],
      hnorm_mem u, TauCeti.Hexacode.mem_code]
    simp only [hα₄, hα₅, hβ₄, hβ₅, Equiv.Perm.coe_one, id_eq, AddEquiv.trans_apply,
      AddEquiv.apply_symm_apply]
    exact hhex_iff (u 0) (u 1) (u 2) (u 3) (u 4) (u 5)
  · let σ : Equiv.Perm (Fin 6) := Equiv.swap 4 5
    refine ⟨fun j ↦ (eNorm (σ j)).trans (sMul j), σ, fun w ↦ ?_⟩
    let u : Fin 6 → F := fun j ↦ eNorm j (w j)
    rw [show w = fun j ↦ (eNorm j).symm (u j) from funext fun j ↦ by simp [u],
      hnorm_mem u, TauCeti.Hexacode.mem_code]
    have hσ : σ 0 = 0 ∧ σ 1 = 1 ∧ σ 2 = 2 ∧ σ 3 = 3 ∧ σ 4 = 5 ∧ σ 5 = 4 := by decide
    simp only [hα₄, hα₅, hβ₄, hβ₅, AddEquiv.trans_apply,
      hσ.1, hσ.2.1, hσ.2.2.1, hσ.2.2.2.1, hσ.2.2.2.2.1, hσ.2.2.2.2.2, AddEquiv.apply_symm_apply]
    rw [and_comm (a := u 4 = _)]; exact hhex_iff (u 0) (u 1) (u 2) (u 3) (u 5) (u 4)

end Hexacode

/-! ### Part 2: Extended Binary Golay `[24, 12, 8]` Uniqueness -/

section BinaryGolayUniqueness

noncomputable section

private abbrev F4 : Type := GaloisField 2 2
private local instance instFintypeF4 : Fintype F4 := Fintype.ofFinite F4
private lemma natCard_F4 : Nat.card F4 = 4 := GaloisField.card 2 2 (by decide)
private lemma fintypeCard_F4 : Fintype.card F4 = 4 := by
  rw [← Nat.card_eq_fintype_card]; exact natCard_F4
private lemma zmod2_cases (r : ZMod 2) : r = 0 ∨ r = 1 := by revert r; decide
private lemma zmod2_eq_one_of_ne_zero {r : ZMod 2} (hr : r ≠ 0) : r = 1 :=
  (zmod2_cases r).resolve_left hr
private lemma zmod2_add_self {ι : Type*} (x : ι → ZMod 2) : x + x = 0 :=
  funext fun i ↦ CharTwo.add_self_eq_zero (x i)
private lemma zmod2_eq_of_add_eq_zero {ι : Type*} {x y : ι → ZMod 2} (h : x + y = 0) : x = y :=
  funext fun i ↦ CharTwo.add_eq_zero.mp (congrFun h i)
private lemma hammingNorm_comp_equiv {ι κ R : Type*} [Fintype ι] [Fintype κ] [Zero R]
    [DecidableEq R] (e : κ ≃ ι) (x : ι → R) : hammingNorm (fun p ↦ x (e p)) = hammingNorm x := by
  simp only [hammingNorm]
  exact Finset.card_bij (fun p _ ↦ e p) (fun _ hp ↦ by simpa using hp)
    (fun _ _ _ _ h ↦ e.injective h) (fun i hi ↦ ⟨e.symm i, by simpa using hi, e.apply_symm_apply i⟩)

private lemma reindex_golay_props {κ : Type*} [Fintype κ]
    (B : Submodule (ZMod 2) (Fin 24 → ZMod 2)) (e : κ ≃ Fin 24) (hcard : Nat.card B = 4096)
    (hde : TauCeti.BinaryCode.IsDoublyEven B) (hmin : ∀ x ∈ B, x ≠ 0 → 8 ≤ hammingNorm x) :
    Nat.card (TauCeti.reindex B e) = 4096 ∧ TauCeti.BinaryCode.IsDoublyEven (TauCeti.reindex B e) ∧
    (∀ y ∈ TauCeti.reindex B e, y ≠ 0 → 8 ≤ hammingNorm y) :=
  ⟨(TauCeti.isPermutationEquivalent_reindex B e).card_eq.trans hcard,
   TauCeti.BinaryCode.isDoublyEven_iff.mpr fun y hy ↦ by
     obtain ⟨x, hx, hxy⟩ := TauCeti.mem_reindex.mp hy
     rw [show y = fun p ↦ x (e p) from funext fun p ↦ (hxy p).symm, hammingNorm_comp_equiv]
     exact (TauCeti.BinaryCode.isDoublyEven_iff.mp hde) x hx,
   fun y hy hy0 ↦ by
     obtain ⟨x, hx, hxy⟩ := TauCeti.mem_reindex.mp hy
     have hy_eq : y = fun p ↦ x (e p) := funext fun p ↦ (hxy p).symm
     rw [hy_eq, hammingNorm_comp_equiv]
     exact hmin x hx fun hz ↦ hy0 (by rw [hy_eq]; ext p; simp [hz])⟩

private def tetrad (i : Fin 6) : Fin 6 × F4 → ZMod 2 := fun p ↦ if p.1 = i then 1 else 0
private lemma hammingNorm_tetrad (i : Fin 6) : hammingNorm (tetrad i) = 4 := by
  rw [hammingNorm, show (Finset.univ.filter fun p : Fin 6 × F4 ↦ tetrad i p ≠ 0) =
      ({i} : Finset (Fin 6)) ×ˢ (Finset.univ : Finset F4) by ext ⟨j, a⟩; simp [tetrad, eq_comm],
    Finset.card_product, Finset.card_singleton, Finset.card_univ, fintypeCard_F4, one_mul]
private def colParity (x : Fin 6 × F4 → ZMod 2) (i : Fin 6) : ZMod 2 := ∑ a : F4, x (i, a)
private def colParity0Lin : (Fin 6 × F4 → ZMod 2) →ₗ[ZMod 2] ZMod 2 where
  toFun y := colParity y 0
  map_add' _ _ := by simp [colParity, Finset.sum_add_distrib]
  map_smul' _ _ := by simp [colParity, Finset.mul_sum]
private lemma dotProduct_tetrad (x : Fin 6 × F4 → ZMod 2) (i : Fin 6) :
    x ⬝ᵥ tetrad i = colParity x i := by
  simp only [dotProduct, tetrad, colParity, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single i (fun _ _ hji ↦ by simp [hji]) (fun h ↦ absurd (Finset.mem_univ i) h)]
  simp
private def colProj (u : F4 → ZMod 2) : F4 := ∑ a : F4, u a • a
private def mogProj : (Fin 6 × F4 → ZMod 2) →ₗ[ZMod 2] (Fin 6 → F4) where
  toFun x j := colProj (fun a ↦ x (j, a))
  map_add' _ _ := by ext j; simp [colProj, add_smul, Finset.sum_add_distrib]
  map_smul' _ _ := by ext j; simp [colProj, mul_smul, Finset.smul_sum]
private def topParity : (Fin 6 × F4 → ZMod 2) →ₗ[ZMod 2] ZMod 2 where
  toFun x := ∑ j : Fin 6, x (j, 0)
  map_add' _ _ := by simp [Finset.sum_add_distrib]
  map_smul' _ _ := by simp [Finset.mul_sum]
private def pair4 (c w : F4) : ZMod 2 := by
  classical exact if c = 0 ∨ w = 0 ∨ c = w then 0 else 1

private lemma f4_omega_facts :
    let ω := TauCeti.Hexacode.omega
    ω ≠ 0 ∧ ω ≠ 1 ∧ ω ^ 2 ≠ 0 ∧ ω ^ 2 ≠ 1 ∧ ω ^ 2 ≠ ω ∧
    (1 : F4) + ω = ω ^ 2 ∧ (1 : F4) + ω ^ 2 = ω ∧ ω + ω ^ 2 = 1 := by
  have hω := TauCeti.Hexacode.omega_sq_add_omega_add_one
  have h2 : (2 : F4) = 0 := TauCeti.two_eq_zero_of_natCard_eq_four natCard_F4
  obtain ⟨hω0, hω1⟩ := (TauCeti.sq_add_self_add_one_eq_zero_iff_of_natCard_eq_four natCard_F4).mp hω
  exact ⟨hω0, hω1, pow_ne_zero 2 hω0, fun h ↦ hω0 (by linear_combination hω - h - h2),
    fun h ↦ one_ne_zero (by linear_combination hω - h - TauCeti.Hexacode.omega * h2),
    (add_eq_zero_iff_of_four natCard_F4 _ _).mp (by linear_combination hω),
    by linear_combination hω - TauCeti.Hexacode.omega * h2, by linear_combination hω - h2⟩

private lemma sum_F4 {M : Type*} [AddCommMonoid M] (f : F4 → M) :
    ∑ a : F4, f a = f 0 + f 1 + f TauCeti.Hexacode.omega + f (TauCeti.Hexacode.omega ^ 2) := by
  classical
  obtain ⟨hω0, hω1, hω20, hω21, hω2ω, _, _, _⟩ := f4_omega_facts
  rw [TauCeti.univ_eq_zero_one_root_sq natCard_F4 TauCeti.Hexacode.omega_sq_add_omega_add_one,
    Finset.sum_insert (by simp [hω0.symm, hω20.symm]),
    Finset.sum_insert (by simp [hω1.symm, hω21.symm]),
    Finset.sum_insert (by simpa using hω2ω.symm), Finset.sum_singleton]; ac_rfl

private lemma even_col_props (u : F4 → ZMod 2) (he : ∑ a : F4, u a = 0) :
    (colProj u = 0 ↔ ∀ a : F4, u a = u 0) ∧ (colProj u ≠ 0 → hammingNorm u = 2) ∧
    (∀ c : F4, u c + u 0 = pair4 c (colProj u)) := by
  have hω := TauCeti.Hexacode.omega_sq_add_omega_add_one
  obtain ⟨hω0, hω1, hω20, hω21, hω2ω, h1ω, h1ω2, hωω2⟩ := f4_omega_facts
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  rw [sum_F4] at he
  have hproj : colProj u = u 1 • (1 : F4) + u TauCeti.Hexacode.omega • TauCeti.Hexacode.omega +
      u (TauCeti.Hexacode.omega ^ 2) • TauCeti.Hexacode.omega ^ 2 := by simp [colProj, sum_F4]
  have hnorm : hammingNorm u = (if u 0 = 0 then 0 else 1) + (if u 1 = 0 then 0 else 1) +
      (if u TauCeti.Hexacode.omega = 0 then 0 else 1) +
      (if u (TauCeti.Hexacode.omega ^ 2) = 0 then 0 else 1) := by
    simp only [hammingNorm, Finset.card_filter, sum_F4, ite_not]
  have hu_all : ∀ P : F4 → Prop, (∀ a : F4, P a) ↔
      P 0 ∧ P 1 ∧ P TauCeti.Hexacode.omega ∧ P (TauCeti.Hexacode.omega ^ 2) := fun P ↦
    ⟨fun h ↦ ⟨h _, h _, h _, h _⟩, fun ⟨h0, h1, h2', h3⟩ a ↦ by
      rcases four_cases natCard_F4 hω a with rfl | rfl | rfl | rfl <;> assumption⟩
  rw [hu_all, hu_all]
  generalize u 0 = z0 at he hnorm ⊢; generalize u 1 = z1 at he hproj hnorm ⊢
  generalize u TauCeti.Hexacode.omega = z2 at he hproj hnorm ⊢
  generalize u (TauCeti.Hexacode.omega ^ 2) = z3 at he hproj hnorm ⊢
  rcases zmod2_cases z0 with rfl | rfl <;> rcases zmod2_cases z1 with rfl | rfl <;>
    rcases zmod2_cases z2 with rfl | rfl <;> rcases zmod2_cases z3 with rfl | rfl <;>
    simp_all [pair4, add_self_eq_zero_of_four natCard_F4,
      hω0.symm, hω1.symm, hω20.symm, hω21.symm, hω2ω.symm]

private lemma pair4_add_left (c₁ c₂ w : F4) : pair4 (c₁ + c₂) w = pair4 c₁ w + pair4 c₂ w := by
  have hω := TauCeti.Hexacode.omega_sq_add_omega_add_one
  obtain ⟨hω0, hω1, hω20, hω21, hω2ω, h1ω, h1ω2, hωω2⟩ := f4_omega_facts
  have hω1' : TauCeti.Hexacode.omega + 1 = TauCeti.Hexacode.omega ^ 2 := by rw [add_comm, h1ω]
  have hω21' : TauCeti.Hexacode.omega ^ 2 + 1 = TauCeti.Hexacode.omega := by rw [add_comm, h1ω2]
  have hω2ω' : TauCeti.Hexacode.omega ^ 2 + TauCeti.Hexacode.omega = 1 := by rw [add_comm, hωω2]
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  rcases four_cases natCard_F4 hω c₁ with rfl | rfl | rfl | rfl <;>
    rcases four_cases natCard_F4 hω c₂ with rfl | rfl | rfl | rfl <;>
    rcases four_cases natCard_F4 hω w with rfl | rfl | rfl | rfl <;>
    simp [pair4, h1ω, h1ω2, hωω2, hω1', hω21', hω2ω', h11, add_self_eq_zero_of_four natCard_F4,
      hω0, hω1, hω20, hω21, hω2ω, hω0.symm, hω1.symm, hω20.symm, hω21.symm, hω2ω.symm]

private lemma pair4_comm (c w : F4) : pair4 c w = pair4 w c := by
  simp only [pair4]; by_cases h1 : c = 0 <;> by_cases h2 : w = 0 <;> by_cases h3 : c = w <;>
    simp_all [eq_comm]
private lemma pair4_smul_left (r : ZMod 2) (c w : F4) : pair4 (r • c) w = r * pair4 c w := by
  rcases zmod2_cases r with rfl | rfl
  · simp [pair4]
  · simp [one_smul]
private def pair4DualMap : (Fin 6 → F4) →ₗ[ZMod 2] ((Fin 6 → F4) →ₗ[ZMod 2] ZMod 2) where
  toFun v :=
    { toFun := fun w ↦ ∑ j : Fin 6, pair4 (v j) (w j)
      map_add' := fun _ _ ↦ by
        simp only [Pi.add_apply, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by
          rw [pair4_comm, pair4_add_left, pair4_comm, pair4_comm _ (v j)]
      map_smul' := fun r w ↦ by
        simp only [RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by
          rw [Pi.smul_apply, pair4_comm, pair4_smul_left, pair4_comm] }
  map_add' _ _ := by ext w; simp [pair4_add_left, Finset.sum_add_distrib]
  map_smul' _ _ := by ext w; simp [pair4_smul_left, Finset.mul_sum]
private lemma finrank_zmod2_of_card {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [Finite V] {n : ℕ} (h : Nat.card V = 2 ^ n) : Module.finrank (ZMod 2) V = n := by
  have : Fintype V := Fintype.ofFinite V
  have hc := Module.card_eq_pow_finrank (K := ZMod 2) (V := V)
  rw [← Nat.card_eq_fintype_card, h, ZMod.card 2] at hc
  exact (Nat.pow_right_injective (by norm_num) hc).symm

private lemma pair4DualMap_surjective : Function.Surjective pair4DualMap := by
  classical
  have hinj : Function.Injective pair4DualMap := fun v₁ v₂ h ↦ by
    ext j; by_contra hne
    have hdiff : v₁ j + v₂ j ≠ 0 := by rwa [ne_eq, add_eq_zero_iff_of_four natCard_F4]
    obtain ⟨hω0, hω1, _, _, _, _, _, _⟩ := f4_omega_facts
    obtain ⟨w₀, hw0, hwv⟩ : ∃ w₀ : F4, w₀ ≠ 0 ∧ v₁ j + v₂ j ≠ w₀ := by
      by_cases h1 : v₁ j + v₂ j = 1
      · exact ⟨TauCeti.Hexacode.omega, hω0, by rw [h1]; exact hω1.symm⟩
      · exact ⟨1, one_ne_zero, h1⟩
    have hev : pair4DualMap (v₁ + v₂) (Pi.single j w₀) = 0 := by
      rw [map_add, h, LinearMap.add_apply]; exact CharTwo.add_self_eq_zero _
    have hval : pair4DualMap (v₁ + v₂) (Pi.single j w₀) = pair4 (v₁ j + v₂ j) w₀ := by
      simp only [pair4DualMap, LinearMap.coe_mk, AddHom.coe_mk]
      rw [Finset.sum_eq_single j (fun _ _ hkj ↦ by simp [hkj, pair4])
        (fun hj ↦ absurd (Finset.mem_univ j) hj)]; simp
    have hnot : ¬ (v₁ j + v₂ j = 0 ∨ w₀ = 0 ∨ v₁ j + v₂ j = w₀) := by
      push Not; exact ⟨hdiff, hw0, hwv⟩
    rw [hval, pair4, ite_eq_right_iff.mpr fun hc ↦ absurd hc hnot] at hev; exact one_ne_zero hev
  have : Finite ((Fin 6 → F4) →ₗ[ZMod 2] ZMod 2) :=
    Finite.of_injective DFunLike.coe DFunLike.coe_injective
  have : Fintype ((Fin 6 → F4) →ₗ[ZMod 2] ZMod 2) := Fintype.ofFinite _
  have hcard1 : Fintype.card (Fin 6 → F4) = 4096 := by simp [fintypeCard_F4]
  have hdim : Module.finrank (ZMod 2) (Fin 6 → F4) = 12 :=
    finrank_zmod2_of_card (n := 12) (by rw [Nat.card_eq_fintype_card, hcard1]; norm_num)
  have hcard2 : Fintype.card ((Fin 6 → F4) →ₗ[ZMod 2] ZMod 2) = 4096 := by
    rw [Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card 2, Subspace.dual_finrank_eq, hdim]
    norm_num
  exact ((Fintype.bijective_iff_injective_and_card pair4DualMap).mpr ⟨hinj, by rw [hcard1,
    hcard2]⟩).2

private lemma card_filter_hammingNorm_eq (k : ℕ) :
    (Finset.univ.filter (fun x : Fin 24 → ZMod 2 ↦ hammingNorm x = k)).card = Nat.choose 24 k := by
  let suppEquiv : (Fin 24 → ZMod 2) ≃ Finset (Fin 24) :=
    { toFun := fun x ↦ Finset.univ.filter (fun i ↦ x i ≠ 0)
      invFun := fun s i ↦ if i ∈ s then 1 else 0
      left_inv := fun x ↦ funext fun i ↦ by
        by_cases h : x i = 0 <;> simp [h, zmod2_eq_one_of_ne_zero]
      right_inv := fun s ↦ by ext i; simp }
  rw [show Nat.choose 24 k = ((Finset.univ : Finset (Fin 24)).powersetCard k).card by simp]
  refine Finset.card_bij (fun x _ ↦ suppEquiv x)
    (fun x hx ↦ Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_filter.mp hx).2⟩)
    (fun _ _ _ _ h ↦ suppEquiv.injective h)
    (fun s hs ↦ ⟨suppEquiv.symm s, ?_, suppEquiv.apply_symm_apply s⟩)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, hammingNorm]
  rw [show (Finset.univ.filter fun i ↦ suppEquiv.symm s i ≠ 0) =
    s from suppEquiv.apply_symm_apply s]
  exact (Finset.mem_powersetCard.mp hs).2

private lemma exists_sextet_equiv (C : Submodule (ZMod 2) (Fin 24 → ZMod 2))
    (hcard : Nat.card C = 4096) (hmin : ∀ x ∈ C, x ≠ 0 → 8 ≤ hammingNorm x) :
    ∃ e : Fin 6 × F4 ≃ Fin 24, ∀ i j : Fin 6, tetrad i + tetrad j ∈ TauCeti.reindex C e := by
  classical
  let Q := (Fin 24 → ZMod 2) ⧸ C; let q : (Fin 24 → ZMod 2) → Q := Submodule.Quotient.mk
  have : Fintype Q := Fintype.ofFinite Q
  have hQcard : Fintype.card Q = 4096 := by
    have hmul := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup C.toAddSubgroup
    have htot : Nat.card (Fin 24 → ZMod 2) = 4096 * 4096 := by
      rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin, ZMod.card 2]; norm_num
    change Nat.card (Fin 24 → ZMod 2) = Nat.card Q * Nat.card C at hmul
    rw [← Nat.card_eq_fintype_card]; rw [htot, hcard] at hmul; omega
  have hq_eq : ∀ x y : Fin 24 → ZMod 2, q x = q y ↔ x + y ∈ C := fun x y ↦ by
    rw [Submodule.Quotient.eq,
      show x - y = x +
        y from funext fun i ↦ by rw [Pi.sub_apply, sub_eq_add_neg, CharTwo.neg_eq]; rfl]
  let S_le3 : Finset (Fin 24 → ZMod 2) := Finset.univ.filter (fun x ↦ hammingNorm x ≤ 3)
  have hS_le3_card : S_le3.card = 2325 := by
    rw [show S_le3 = (Finset.range 4).biUnion (fun k ↦ Finset.univ.filter (fun x ↦ hammingNorm x =
      k))
      from by ext x; simp [S_le3]; omega, Finset.card_biUnion]
    · simp only [card_filter_hammingNorm_eq]; decide
    · intro a _ b _ hab; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
      intro x h1 h2; exact hab ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  have hq_inj_le3 : Set.InjOn q S_le3 := fun x hx y hy hxy ↦ by
    simp only [Finset.mem_coe, S_le3, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
    have := TauCeti.hammingNorm_add_add_two_mul_card_support_inter x y
    refine zmod2_eq_of_add_eq_zero (by_contra fun hne ↦ ?_)
    have := hmin _ ((hq_eq x y).mp hxy) hne; omega
  let U : Finset Q := Finset.univ \ S_le3.image q
  have hU_card : U.card = 1771 := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hQcard,
      Finset.card_image_of_injOn hq_inj_le3, hS_le3_card]
  let S_4 : Finset (Fin 24 → ZMod 2) := Finset.univ.filter (fun x ↦ hammingNorm x = 4)
  have hS4_card : S_4.card = 10626 := by rw [card_filter_hammingNorm_eq 4]; decide
  have hS4_maps : ∀ x ∈ S_4, q x ∈ U := fun x hx ↦ by
    simp only [S_4, U, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and,
      Finset.mem_image] at hx ⊢
    rintro ⟨y, hy, hyx⟩; simp only [S_le3, Finset.mem_filter, Finset.mem_univ, true_and] at hy
    have := TauCeti.hammingNorm_add_add_two_mul_card_support_inter x y
    have hxy := zmod2_eq_of_add_eq_zero (by_contra fun hne ↦ by
      have := hmin _ ((hq_eq x y).mp hyx.symm) hne; omega)
    subst hxy; omega
  let fiber (u : Q) : Finset (Fin 24 → ZMod 2) := S_4.filter (fun x ↦ q x = u)
  have hfiber_disj : ∀ u : Q, Set.PairwiseDisjoint (fiber u : Set (Fin 24 → ZMod 2))
      (fun x ↦ Finset.univ.filter (fun i ↦ x i ≠ 0)) := fun u x hx y hy hxy ↦ by
    simp only [Finset.mem_coe, fiber, Finset.mem_filter, S_4, Finset.mem_univ, true_and] at hx hy
    dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro i hi1 hi2
    have := hmin _ ((hq_eq x y).mp (hx.2.trans hy.2.symm))
      (fun hz ↦ hxy (zmod2_eq_of_add_eq_zero hz))
    have := TauCeti.hammingNorm_add_add_two_mul_card_support_inter x y
    have : 0 < (Finset.univ.filter (fun j ↦ x j ≠ 0 ∧ y j ≠ 0)).card := Finset.card_pos.mpr
      ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i,
        (Finset.mem_filter.mp hi1).2, (Finset.mem_filter.mp hi2).2⟩⟩
    omega
  have hfiber_le : ∀ u ∈ U, (fiber u).card ≤ 6 := fun u _ ↦ by
    have hbi := Finset.card_biUnion (hfiber_disj u)
    have hsum4 : ∑ x ∈ fiber u, (Finset.univ.filter (fun i : Fin 24 ↦ x i ≠ 0)).card =
        4 * (fiber u).card := by
      have h4 : ∀ x ∈ fiber u, (Finset.univ.filter (fun i : Fin 24 ↦ x i ≠ 0)).card = 4 :=
        fun x hx ↦ (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2
      rw [Finset.sum_congr rfl h4, Finset.sum_const, smul_eq_mul, mul_comm]
    have : ((fiber u).biUnion (fun x ↦ Finset.univ.filter (fun i ↦ x i ≠ 0))).card ≤ 24 :=
      (Finset.card_le_card (Finset.subset_univ _)).trans (by simp)
    omega
  obtain ⟨u₀, hu₀⟩ : U.Nonempty := Finset.card_pos.mp (by omega)
  have hfiber_eq : (fiber u₀).card = 6 := by
    have hsum_eq : ∑ u ∈ U, (fiber u).card = 10626 := by
      rw [← hS4_card]; simpa [fiber] using (Finset.card_eq_sum_card_fiberwise hS4_maps).symm
    have hconst : ∑ _u ∈ U, 6 = 10626 := by rw [Finset.sum_const, smul_eq_mul, hU_card]
    by_contra hne
    have := Finset.sum_lt_sum hfiber_le ⟨u₀, hu₀, lt_of_le_of_ne (hfiber_le u₀ hu₀) hne⟩; omega
  let e6 : Fin 6 ≃ fiber u₀ := (Fintype.equivFinOfCardEq (by simp [hfiber_eq])).symm
  let supp (i : Fin 6) : Finset (Fin 24) := Finset.univ.filter (fun k ↦ (e6 i).1 k ≠ 0)
  have hsupp_card : ∀ i : Fin 6, (supp i).card = 4 := fun i ↦
    (Finset.mem_filter.mp (Finset.mem_filter.mp (e6 i).2).1).2
  have hsupp_disj : ∀ i j : Fin 6, i ≠ j → Disjoint (supp i) (supp j) := fun i j hij ↦
    hfiber_disj u₀ (e6 i).2 (e6 j).2 (fun h ↦ hij (e6.injective (Subtype.ext h)))
  let eCol (i : Fin 6) : F4 ≃ supp i :=
    Fintype.equivOfCardEq (by rw [fintypeCard_F4, Fintype.card_coe, hsupp_card i])
  let f24 : Fin 6 × F4 → Fin 24 := fun p ↦ (eCol p.1 p.2).1
  have hf24_inj : Function.Injective f24 := fun ⟨i₁, a₁⟩ ⟨i₂, a₂⟩ h ↦ by
    by_cases hi : i₁ = i₂
    · subst hi; exact Prod.ext rfl ((eCol i₁).injective (Subtype.ext h))
    · exact absurd (show (eCol i₁ a₁).1 ∈ supp i₂ by
        change f24 (i₁, a₁) ∈ supp i₂; rw [h]; exact (eCol i₂ a₂).2)
        (Finset.disjoint_left.mp (hsupp_disj i₁ i₂ hi) (eCol i₁ a₁).2)
  let e : Fin 6 × F4 ≃ Fin 24 := Equiv.ofBijective f24
    ((Fintype.bijective_iff_injective_and_card f24).mpr ⟨hf24_inj, by simp [fintypeCard_F4]⟩)
  refine ⟨e, fun i j ↦ TauCeti.mem_reindex.mpr ⟨(e6 i).1 + (e6 j).1,
    (hq_eq _ _).mp ((Finset.mem_filter.mp (e6 i).2).2.trans (Finset.mem_filter.mp (e6 j).2).2.symm),
    fun ⟨k, a⟩ ↦ ?_⟩⟩
  have hmem_k : ∀ m : Fin 6, (e6 m).1 (e (k, a)) = if k = m then 1 else 0 := fun m ↦ by
    by_cases hkm : k = m
    · subst hkm; simp only [↓reduceIte]
      exact zmod2_eq_one_of_ne_zero (Finset.mem_filter.mp (eCol k a).2).2
    · have hnot : e (k, a) ∉ supp m := Finset.disjoint_left.mp (hsupp_disj k m hkm) (eCol k a).2
      simp [hkm, show (e6 m).1 (e (k, a)) = 0 by simpa [supp] using hnot]
  simp [tetrad, hmem_k]

private lemma sum_tetrad_eq_const (b : Fin 6 → ZMod 2) :
    (fun p : Fin 6 × F4 ↦ b p.1) =
      ∑ j ∈ Finset.univ.filter (fun j : Fin 6 ↦ b j ≠ 0), tetrad j := by
  ext ⟨j, a⟩; simp only [Finset.sum_apply, tetrad]
  by_cases hj : b j = 0
  · rw [Finset.sum_eq_zero fun k hk ↦ by
      simp [show j ≠ k from fun h ↦ (Finset.mem_filter.mp hk).2 (h ▸ hj)]]; exact hj
  · rw [Finset.sum_eq_single j (fun k _ hkj ↦ by simp [Ne.symm hkj])
      (fun h ↦ absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩) h)]
    simp [zmod2_eq_one_of_ne_zero hj]
private lemma even_card_support_iff (b : Fin 6 → ZMod 2) :
    Even (Finset.univ.filter (fun j : Fin 6 ↦ b j ≠ 0)).card ↔ ∑ j : Fin 6, b j = 0 := by
  rw [show ∑ j : Fin 6, b j = ((Finset.univ.filter (fun j : Fin 6 ↦ b j ≠ 0)).card : ZMod 2) by
    rw [← Finset.sum_filter_ne_zero,
      Finset.sum_congr rfl fun j hj ↦ zmod2_eq_one_of_ne_zero (Finset.mem_filter.mp hj).2,
      Finset.sum_const, nsmul_eq_mul, mul_one], ZMod.natCast_eq_zero_iff, even_iff_two_dvd]
private lemma natCard_evenSumFin6 :
    Nat.card {b : Fin 6 → ZMod 2 // ∑ j : Fin 6, b j = 0} = 32 := by
  let ev : (Fin 5 → ZMod 2) ≃ {b : Fin 6 → ZMod 2 // ∑ j : Fin 6, b j = 0} :=
    { toFun := fun a ↦ ⟨Fin.cons (∑ i : Fin 5, a i) a, by
        simp [Fin.sum_univ_succ, CharTwo.add_self_eq_zero]⟩
      invFun := fun b i ↦ b.1 i.succ, left_inv := fun _ ↦ by ext i; simp
      right_inv := fun b ↦ by
        ext j; refine Fin.cases ?_ (fun _ ↦ rfl) j
        exact (CharTwo.add_eq_zero.mp (by simpa [Fin.sum_univ_succ] using b.2)).symm }
  rw [← Nat.card_congr ev, Nat.card_eq_fintype_card]; simp
private def canonicalMOGEven : Submodule (ZMod 2) (Fin 6 × F4 → ZMod 2) where
  carrier := {y | (∀ j : Fin 6, colParity y j = 0) ∧
    mogProj y ∈ TauCeti.Hexacode.code TauCeti.Hexacode.omega ∧ topParity y = 0}
  zero_mem' := ⟨fun _ ↦ by simp [colParity], by simp [map_zero], by simp [topParity]⟩
  add_mem' := fun ⟨hx1, hx2, hx3⟩ ⟨hy1, hy2, hy3⟩ ↦
    ⟨fun j ↦ by simpa [colParity, Finset.sum_add_distrib] using congrArg₂ (· + ·) (hx1 j) (hy1 j),
     by rw [map_add]; exact Submodule.add_mem _ hx2 hy2, by rw [map_add, hx3, hy3, add_zero]⟩
  smul_mem' := fun r _ ⟨hx1, hx2, hx3⟩ ↦
    ⟨fun j ↦ by simpa [colParity, Finset.mul_sum] using congrArg (r * ·) (hx1 j),
     by rw [map_smul]; rcases zmod2_cases r with rfl | rfl <;> simp [hx2],
     by rw [map_smul, hx3, smul_zero]⟩
private lemma mog_normalize (C : Submodule (ZMod 2) (Fin 24 → ZMod 2))
    (hcard : Nat.card C = 4096) (hde : TauCeti.BinaryCode.IsDoublyEven C)
    (hmin : ∀ x ∈ C, x ≠ 0 → 8 ≤ hammingNorm x) :
    ∃ e : Fin 6 × F4 ≃ Fin 24,
      canonicalMOGEven ≤ TauCeti.reindex C e ∧ Nat.card canonicalMOGEven = 2048 := by
  classical
  obtain ⟨e₀, he₀⟩ := exists_sextet_equiv C hcard hmin
  let D := TauCeti.reindex C e₀
  obtain ⟨hD_card, hD_de, hD_min⟩ := reindex_golay_props C e₀ hcard hde hmin
  have hD_dim : Module.finrank (ZMod 2) D = 12 := finrank_zmod2_of_card (n := 12) hD_card
  have hD_dual : D.IsSelfDual := hD_de.isSelfOrthogonal.isSelfDual_of_card_le_two_mul_finrank (by
    rw [Fintype.card_prod, Fintype.card_fin, fintypeCard_F4]
    change 6 * 4 ≤ 2 * Module.finrank (ZMod 2) D; rw [hD_dim])
  have ht0_notD : tetrad 0 ∉ D := fun h ↦ by
    have := hD_min _ h (fun hz ↦ by have := congrFun hz (0, 0); simp [tetrad] at this)
    rw [hammingNorm_tetrad] at this; omega
  have hcol_const : ∀ y ∈ D, ∀ i : Fin 6, colParity y i = colParity y 0 := fun y hy i ↦ by
    have hdot := (Submodule.isSelfOrthogonal_iff.mp hD_de.isSelfOrthogonal) y hy _ (he₀ i 0)
    rw [dotProduct_add, dotProduct_tetrad, dotProduct_tetrad] at hdot
    exact CharTwo.add_eq_zero.mp hdot
  let cp0 : D →ₗ[ZMod 2] ZMod 2 := colParity0Lin.domRestrict D
  have hcp0_surj : Function.Surjective cp0 := fun r ↦ by
    rcases zmod2_cases r with rfl | rfl
    · exact ⟨0, by simp [cp0, colParity0Lin, colParity]⟩
    · by_contra hno; push Not at hno
      refine ht0_notD (hD_dual.euclideanDual_eq ▸ Submodule.mem_euclideanDual.mpr fun y hy ↦ ?_)
      rw [dotProduct_tetrad]
      exact by_contra fun h0 ↦ hno ⟨y, hy⟩ (zmod2_eq_one_of_ne_zero h0)
  let E₀ : Submodule (ZMod 2) (Fin 6 × F4 → ZMod 2) := D ⊓ LinearMap.ker colParity0Lin
  have hE₀_mem : ∀ y, y ∈ E₀ ↔ y ∈ D ∧ ∀ j : Fin 6, colParity y j = 0 := fun y ↦
    ⟨fun ⟨hy, h0⟩ ↦ ⟨hy, fun j ↦ by rw [hcol_const y hy j]; exact h0⟩, fun ⟨hy, hj⟩ ↦ ⟨hy, hj 0⟩⟩
  have hE₀_card : Nat.card E₀ = 2048 := by
    have hker : Nat.card (LinearMap.ker cp0) = Nat.card E₀ := Nat.card_congr
      { toFun := fun x ↦ ⟨x.1.1, (hE₀_mem _).mpr ⟨x.1.2, fun j ↦ by
          rw [hcol_const _ x.1.2 j]; exact x.2⟩⟩
        invFun := fun y ↦ ⟨⟨y.1, ((hE₀_mem _).mp y.2).1⟩, ((hE₀_mem _).mp y.2).2 0⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
    have hmul := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup
      (LinearMap.ker cp0).toAddSubgroup
    have hq : Nat.card (D ⧸ LinearMap.ker cp0) = 2 := by
      rw [Nat.card_congr (cp0.quotKerEquivOfSurjective hcp0_surj).toEquiv,
        Nat.card_eq_fintype_card, ZMod.card 2]
    change Nat.card D = Nat.card (D ⧸ LinearMap.ker cp0) * Nat.card (LinearMap.ker cp0) at hmul
    rw [hD_card, hq] at hmul; omega
  have hsum_tetrad_mem : ∀ S : Finset (Fin 6), Even S.card → (∑ j ∈ S, tetrad j) ∈ E₀ :=
    fun S ⟨k, hk⟩ ↦ (hE₀_mem _).mpr ⟨by
      rw [show ∑ j ∈ S, tetrad j = ∑ j ∈ S, (tetrad j + tetrad 0) by
        rw [Finset.sum_add_distrib, Finset.sum_const, hk, ← two_mul, mul_nsmul, two_nsmul,
          zmod2_add_self, nsmul_zero, add_zero]]
      exact D.sum_mem fun j _ ↦ he₀ j 0, fun i ↦ by
      simp only [colParity, Finset.sum_apply, tetrad]; rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      by_cases h : i = j
      · simp only [h, ↓reduceIte, Finset.sum_const, Finset.card_univ, fintypeCard_F4]; decide
      · simp [h]⟩
  let πE : E₀ →ₗ[ZMod 2] (Fin 6 → F4) := mogProj.domRestrict E₀
  have hker_mem : ∀ y : E₀, y ∈ LinearMap.ker πE ↔
      ∃ b : Fin 6 → ZMod 2, (∑ j : Fin 6, b j = 0) ∧ y.1 = fun p ↦ b p.1 := fun y ↦ by
    refine ⟨fun hy ↦ ?_, fun ⟨b, _, hy⟩ ↦ funext fun j ↦
      (even_col_props (fun a ↦ y.1 (j, a)) (((hE₀_mem y.1).mp y.2).2 j)).1.mpr
        (fun _ ↦ by simp [hy])⟩
    have hyE := (hE₀_mem y.1).mp y.2; let b : Fin 6 → ZMod 2 := fun j ↦ y.1 (j, 0)
    have hy_eq : y.1 = fun p ↦ b p.1 := funext fun ⟨j, a⟩ ↦
      (even_col_props (fun a ↦ y.1 (j, a)) (hyE.2 j)).1.mp (congrFun hy j) a
    refine ⟨b, (even_card_support_iff b).mp ?_, hy_eq⟩
    let S := Finset.univ.filter (fun j : Fin 6 ↦ b j ≠ 0)
    by_contra hodd; obtain ⟨k, hk⟩ : ∃ k, S.card = 2 * k + 1 := Nat.not_even_iff_odd.mp hodd
    let S' : Finset (Fin 6) := if 0 ∈ S then S.erase 0 else insert 0 S
    have hS'even : Even S'.card := by
      by_cases h0 : (0 : Fin 6) ∈ S
      · have : S'.card + 1 = S.card := by
          simp only [S', h0, ↓reduceIte]; exact Finset.card_erase_add_one h0
        exact ⟨k, by omega⟩
      · have : S'.card = S.card + 1 := by
          simp only [S', h0, ↓reduceIte, Finset.card_insert_of_notMem h0]
        exact ⟨k + 1, by omega⟩
    have ht0 : tetrad 0 = y.1 + ∑ j ∈ S', tetrad j := by
      rw [hy_eq.trans (sum_tetrad_eq_const b)]
      by_cases h0 : (0 : Fin 6) ∈ S
      · simp only [S', h0, ↓reduceIte]
        rw [← Finset.add_sum_erase S tetrad h0, add_assoc, zmod2_add_self, add_zero]
      · simp only [S', h0, ↓reduceIte, Finset.sum_insert h0]
        rw [add_comm (tetrad 0), ← add_assoc, zmod2_add_self, zero_add]
    exact ht0_notD (ht0 ▸ D.add_mem hyE.1 ((hE₀_mem _).mp (hsum_tetrad_mem S' hS'even)).1)
  have hker_card : Nat.card (LinearMap.ker πE) = 32 := by
    rw [← natCard_evenSumFin6]
    exact (Nat.card_congr
      { toFun := fun b : {b : Fin 6 → ZMod 2 // ∑ j : Fin 6, b j = 0} ↦
          ⟨⟨fun p ↦ b.1 p.1, (sum_tetrad_eq_const b.1) ▸
            hsum_tetrad_mem _ ((even_card_support_iff b.1).mpr b.2)⟩,
            (hker_mem _).mpr ⟨b.1, b.2, rfl⟩⟩
        invFun := fun y ↦ ⟨fun j ↦ y.1.1 (j, 0), by
          obtain ⟨b, hb, hy⟩ := (hker_mem y.1).mp y.2
          rwa [show (fun j ↦ y.1.1 (j, 0)) = b by ext j; simp [hy]]⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun y ↦ by
          ext ⟨j, a⟩; obtain ⟨b, _, hy⟩ := (hker_mem y.1).mp y.2; simp [hy] }).symm
  let H : AddSubgroup (Fin 6 → F4) := (LinearMap.range πE).toAddSubgroup
  have hH_card : Nat.card H = 64 := by
    have hmul := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup
      (LinearMap.ker πE).toAddSubgroup
    have hq : Nat.card (E₀ ⧸ LinearMap.ker πE) = Nat.card H :=
      Nat.card_congr πE.quotKerEquivRange.toEquiv
    change Nat.card E₀ = Nat.card (E₀ ⧸ LinearMap.ker πE) * Nat.card (LinearMap.ker πE) at hmul
    rw [hE₀_card, hq, hker_card] at hmul; omega
  have hH_min : ∀ w ∈ H, w ≠ 0 → 4 ≤ hammingNorm w := fun w ⟨⟨x, hx⟩, hw⟩ hw0 ↦ by
    subst hw
    obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin 6, πE ⟨x, hx⟩ j₀ ≠ 0 :=
      by_contra fun hall ↦ hw0 (funext (by push Not at hall; exact hall))
    let S : Finset (Fin 6) := Finset.univ.filter (fun j ↦ πE ⟨x, hx⟩ j = 0 ∧ x (j, 0) = 1)
    let T : Finset (Fin 6) := if Even S.card then S else insert j₀ S
    have hTeven : Even T.card := by
      by_cases hS : Even S.card
      · simp [T, hS]
      · simp only [T, hS, ↓reduceIte, Finset.card_insert_of_notMem (by simp [S, hj₀] : j₀ ∉ S)]
        rcases Nat.not_even_iff_odd.mp hS with ⟨k, hk⟩; exact ⟨k + 1, by omega⟩
    let t := ∑ j ∈ T, tetrad j; have ht_mem : t ∈ E₀ := hsum_tetrad_mem T hTeven
    let x' := x + t; have hx'_mem : x' ∈ E₀ := E₀.add_mem hx ht_mem
    have hπx' : mogProj x' = πE ⟨x, hx⟩ := by
      have ht_ker : mogProj t = 0 := funext fun j ↦
        (even_col_props (fun a ↦ t (j, a)) (((hE₀_mem t).mp ht_mem).2 j)).1.mpr
          fun _ ↦ by simp [t, tetrad]
      change mogProj (x + t) = mogProj x; rw [map_add, ht_ker, add_zero]
    have hx'_col : ∀ j : Fin 6,
        hammingNorm (fun a : F4 ↦ x' (j, a)) = if πE ⟨x, hx⟩ j = 0 then 0 else 2 := fun j ↦ by
      have hcol_ev : ∑ a : F4, x' (j, a) = 0 := ((hE₀_mem x').mp hx'_mem).2 j
      have hcol_p : colProj (fun a ↦ x' (j, a)) = πE ⟨x, hx⟩ j := congrFun hπx' j
      by_cases hwj : πE ⟨x, hx⟩ j = 0
      · simp only [hwj, ↓reduceIte]
        have hconst := (even_col_props (fun a ↦ x' (j, a)) hcol_ev).1.mp (hcol_p.trans hwj)
        have hjT : j ∈ T ↔ j ∈ S := by
          have hne : j ≠ j₀ := fun h ↦ hj₀ (h ▸ hwj)
          by_cases hS : Even S.card <;> simp [T, hS, hne]
        have htj : t (j, 0) = if j ∈ S then 1 else 0 := by
          simp only [t, Finset.sum_apply, tetrad]
          by_cases hmem : j ∈ T
          · rw [Finset.sum_eq_single j (fun k _ hkj ↦ by simp [Ne.symm hkj])
            (fun h ↦ absurd hmem h)]
            simp [hjT.mp hmem]
          · rw [Finset.sum_eq_zero fun k hk ↦ by simp [show j ≠ k from fun h ↦ hmem (h ▸ hk)]]
            simp [show j ∉ S from fun h ↦ hmem (hjT.mpr h)]
        have hx'0 : x' (j, 0) = 0 := by
          change x (j, 0) + t (j, 0) = 0; rw [htj]
          by_cases hx0 : x (j, 0) = 0
          · simp [hx0, show j ∉ S by simp [S, hx0]]
          · have hx1 := zmod2_eq_one_of_ne_zero hx0
            simp only [hx1, show j ∈ S by simp [S, hwj, hx1], ↓reduceIte]; decide
        simp [hammingNorm, fun a ↦ (hconst a).trans hx'0]
      · simp only [hwj, ↓reduceIte]
        exact (even_col_props (fun a ↦ x' (j, a)) hcol_ev).2.1 (by rwa [hcol_p])
    have hx'_norm : hammingNorm x' = 2 * hammingNorm (πE ⟨x, hx⟩) := by
      rw [show hammingNorm x' = ∑ j : Fin 6, hammingNorm (fun a : F4 ↦ x' (j, a)) by
          simp only [hammingNorm, Finset.card_filter, Fintype.sum_prod_type],
        Finset.sum_congr rfl fun j _ ↦ hx'_col j, hammingNorm, Finset.card_filter, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by by_cases h : πE ⟨x, hx⟩ j = 0 <;> simp [h]
    have := hD_min x' ((hE₀_mem x').mp hx'_mem).1 (fun hz ↦ hw0 (by rw [← hπx', hz, map_zero]))
    omega
  obtain ⟨eCol, σ, hHex⟩ := exists_equiv_hexacode_of_card_64_minDist_four natCard_F4
    TauCeti.Hexacode.omega_sq_add_omega_add_one H hH_card hH_min
  let Φ : Fin 6 × F4 ≃ Fin 6 × F4 :=
    { toFun := fun p ↦ (σ p.1, (eCol p.1).symm p.2)
      invFun := fun p ↦ (σ.symm p.1, eCol (σ.symm p.1) p.2)
      left_inv := fun ⟨_, _⟩ ↦ by simp, right_inv := fun ⟨_, _⟩ ↦ by simp }
  let E₀' := TauCeti.reindex E₀ Φ
  have hΦ_proj : ∀ (x : Fin 6 × F4 → ZMod 2) (j : Fin 6),
      mogProj (fun p ↦ x (Φ p)) j = eCol j (mogProj x (σ j)) := fun x j ↦ by
    simp only [mogProj, LinearMap.coe_mk, AddHom.coe_mk, colProj, Φ, Equiv.coe_fn_mk]; rw [map_sum]
    refine Fintype.sum_equiv (eCol j).symm.toEquiv _ _ fun a ↦ ?_
    rw [← show ∀ (r : ZMod 2) (b : F4), r • eCol j b = eCol j (r • b) from
      fun r _ ↦ by rcases zmod2_cases r with rfl | rfl <;> simp]
    exact congrArg (x (σ j, (eCol j).symm a) • ·) (AddEquiv.apply_symm_apply _ a).symm
  have hE₀'_even : ∀ y ∈ E₀', ∀ j : Fin 6, colParity y j = 0 := fun y hy j ↦ by
    obtain ⟨x, hx, hxy⟩ := TauCeti.mem_reindex.mp hy
    rw [show y = fun p ↦ x (Φ p) from funext fun p ↦ (hxy p).symm]
    exact (Fintype.sum_equiv (eCol j).symm.toEquiv _ _ fun _ ↦ rfl).trans
      (((hE₀_mem x).mp hx).2 (σ j))
  have hE₀'_proj : ∀ y ∈ E₀', mogProj y ∈ TauCeti.Hexacode.code TauCeti.Hexacode.omega :=
    fun y hy ↦ by
      obtain ⟨x, hx, hxy⟩ := TauCeti.mem_reindex.mp hy
      rw [show y = fun p ↦ x (Φ p) from funext fun p ↦ (hxy p).symm]
      convert (hHex (mogProj x)).mp ⟨⟨x, hx⟩, rfl⟩ using 1; ext j; exact hΦ_proj x j
  let πE' : E₀' →ₗ[ZMod 2] (Fin 6 → F4) := mogProj.domRestrict E₀'
  let topE' : E₀' →ₗ[ZMod 2] ZMod 2 := topParity.domRestrict E₀'
  have hker_le : LinearMap.ker πE' ≤ LinearMap.ker topE' := fun y hy ↦ by
    obtain ⟨x, hx, hxy⟩ := TauCeti.mem_reindex.mp y.2
    have hy_eq : y.1 = fun p ↦ x (Φ p) := funext fun p ↦ (hxy p).symm
    have hpx : mogProj x = 0 := funext fun k ↦ by
      have hk : mogProj y.1 (σ.symm k) = 0 := congrFun hy (σ.symm k)
      rw [hy_eq, hΦ_proj, Equiv.apply_symm_apply] at hk
      exact (eCol (σ.symm k)).injective (hk.trans (map_zero _).symm)
    obtain ⟨b, hb, hx_eq⟩ := (hker_mem ⟨x, hx⟩).mp hpx
    have hx_eq' : ∀ j a, x (j, a) = b j := fun j a ↦ congrFun hx_eq (j, a)
    change topParity y.1 = 0
    simp only [hy_eq, topParity, LinearMap.coe_mk, AddHom.coe_mk, Φ, Equiv.coe_fn_mk, hx_eq']
    exact (Fintype.sum_equiv σ _ _ fun _ ↦ rfl).trans hb
  let W := LinearMap.range πE'; obtain ⟨W', hW'⟩ := Submodule.exists_isCompl W
  let μ : (Fin 6 → F4) →ₗ[ZMod 2] ZMod 2 :=
    ((Submodule.liftQ (LinearMap.ker πE') topE' hker_le).comp
      πE'.quotKerEquivRange.symm.toLinearMap).comp (W.projectionOnto W' hW')
  have hμ_apply : ∀ y ∈ E₀', μ (mogProj y) = topParity y := fun y hy ↦ by
    have hmemW : mogProj y ∈ W := ⟨⟨y, hy⟩, rfl⟩
    change Submodule.liftQ _ _ hker_le
      (πE'.quotKerEquivRange.symm (W.projectionOnto W' hW' (mogProj y))) = topParity y
    rw [Submodule.projectionOnto_apply_left hW' ⟨mogProj y, hmemW⟩,
      show πE'.quotKerEquivRange.symm ⟨mogProj y, hmemW⟩ = Submodule.Quotient.mk ⟨y, hy⟩ from
        πE'.quotKerEquivRange.injective (by rw [LinearEquiv.apply_symm_apply]; rfl)]; rfl
  obtain ⟨v, hv⟩ := pair4DualMap_surjective μ
  let transV : Fin 6 × F4 ≃ Fin 6 × F4 :=
    { toFun := fun p ↦ (p.1, p.2 + v p.1), invFun := fun p ↦ (p.1, p.2 + v p.1)
      left_inv := fun ⟨_, _⟩ ↦ by simp [add_assoc, add_self_eq_zero_of_four natCard_F4]
      right_inv := fun ⟨_, _⟩ ↦ by simp [add_assoc, add_self_eq_zero_of_four natCard_F4] }
  let E₀'' := TauCeti.reindex E₀' transV
  have hE₀''_le_can : E₀'' ≤ canonicalMOGEven := fun z hz ↦ by
    obtain ⟨y, hy, hyz⟩ := TauCeti.mem_reindex.mp hz
    rw [show z = fun p ↦ y (transV p) from funext fun p ↦ (hyz p).symm]
    have hy_ev := hE₀'_even y hy
    refine ⟨fun j ↦ (Fintype.sum_equiv (Equiv.addRight (v j)) _ _ fun _ ↦ rfl).trans (hy_ev j),
      ?_, ?_⟩
    · rw [show mogProj (fun p ↦ y (transV p)) = mogProj y from funext fun j ↦ by
        simp only [mogProj, LinearMap.coe_mk, AddHom.coe_mk, colProj, transV, Equiv.coe_fn_mk]
        calc ∑ a : F4, y (j, a + v j) • a = ∑ b : F4, y (j, b) • (b + v j) :=
              Fintype.sum_equiv (Equiv.addRight (v j)) _ _ fun _ ↦ by
                simp [add_assoc, add_self_eq_zero_of_four natCard_F4]
          _ = (∑ b : F4, y (j, b) • b) + colParity y j • v j := by
              simp [colParity, smul_add, Finset.sum_add_distrib, Finset.sum_smul]
          _ = ∑ b : F4, y (j, b) • b := by rw [hy_ev j, zero_smul, add_zero]]
      exact hE₀'_proj y hy
    · simp only [topParity, LinearMap.coe_mk, AddHom.coe_mk, transV, Equiv.coe_fn_mk, zero_add]
      simp only [show ∀ j : Fin 6, y (j, v j) = y (j, 0) + pair4 (v j) (mogProj y j) from fun j ↦
        calc y (j, v j) = (y (j, v j) + y (j, 0)) + y (j, 0) := by
              rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
          _ = y (j, 0) + pair4 (v j) (mogProj y j) := by
              rw [(even_col_props (fun a ↦ y (j, a)) (hy_ev j)).2.2 (v j), add_comm]; rfl,
        Finset.sum_add_distrib]
      rw [show ∑ j : Fin 6, pair4 (v j) (mogProj y j) = topParity y from by
        change pair4DualMap v (mogProj y) = topParity y; rw [hv, hμ_apply y hy]]
      exact CharTwo.add_self_eq_zero _
  have hcan_card_le : Nat.card canonicalMOGEven ≤ 2048 := by
    let πCan : canonicalMOGEven →ₗ[ZMod 2] (Fin 6 → F4) := mogProj.domRestrict canonicalMOGEven
    have hmul := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup
      (LinearMap.ker πCan).toAddSubgroup
    have hq_le : Nat.card (canonicalMOGEven ⧸ LinearMap.ker πCan) ≤ 64 := by
      rw [Nat.card_congr πCan.quotKerEquivRange.toEquiv]
      have hle : LinearMap.range πCan ≤
          (TauCeti.Hexacode.code TauCeti.Hexacode.omega).restrictScalars (ZMod 2) :=
        fun _ ⟨y, hy⟩ ↦ hy ▸ y.2.2.1
      calc Nat.card (LinearMap.range πCan)
          ≤ Nat.card ((TauCeti.Hexacode.code TauCeti.Hexacode.omega).restrictScalars (ZMod 2)) :=
            Nat.card_le_card_of_injective (Submodule.inclusion hle)
              (Submodule.inclusion_injective hle)
        _ = 64 := by
            change Nat.card (TauCeti.Hexacode.code TauCeti.Hexacode.omega) = 64
            rw [← TauCeti.Hexacode.galoisFieldCode_def]
            exact TauCeti.Hexacode.natCard_galoisFieldCode
    have hker_le32 : Nat.card (LinearMap.ker πCan) ≤ 32 := by
      rw [← natCard_evenSumFin6]
      exact Nat.card_le_card_of_injective
        (fun y : LinearMap.ker πCan ↦ (⟨fun j ↦ y.1.1 (j, 0), y.1.2.2.2⟩ :
          {b : Fin 6 → ZMod 2 // ∑ j : Fin 6, b j = 0}))
        fun y₁ y₂ h ↦ by
          ext ⟨j, a⟩
          rw [(even_col_props (fun b ↦ y₁.1.1 (j, b)) (y₁.1.2.1 j)).1.mp (congrFun y₁.2 j) a,
            (even_col_props (fun b ↦ y₂.1.1 (j, b)) (y₂.1.2.1 j)).1.mp (congrFun y₂.2 j) a]
          exact congrFun (congrArg Subtype.val h) j
    change Nat.card canonicalMOGEven =
      Nat.card (canonicalMOGEven ⧸ LinearMap.ker πCan) * Nat.card (LinearMap.ker πCan) at hmul
    rw [hmul]; exact Nat.mul_le_mul hq_le hker_le32
  have hE₀''_card : Nat.card E₀'' = 2048 :=
    (TauCeti.isPermutationEquivalent_reindex E₀' transV).card_eq.trans
      ((TauCeti.isPermutationEquivalent_reindex E₀ Φ).card_eq.trans hE₀_card)
  have hcan_card : Nat.card canonicalMOGEven = 2048 := by
    have := Nat.card_le_card_of_injective (Submodule.inclusion hE₀''_le_can)
      (Submodule.inclusion_injective hE₀''_le_can); omega
  have hE₀''_eq_can : E₀'' = canonicalMOGEven := Submodule.eq_of_le_of_finrank_eq hE₀''_le_can
    ((finrank_zmod2_of_card (n := 11) hE₀''_card).trans
      (finrank_zmod2_of_card (n := 11) hcan_card).symm)
  refine ⟨transV.trans (Φ.trans e₀), ?_, hcan_card⟩
  rw [← TauCeti.reindex_reindex, ← TauCeti.reindex_reindex]
  exact hE₀''_eq_can ▸ TauCeti.reindex_mono (TauCeti.reindex_mono
    (fun _ h ↦ ((hE₀_mem _).mp h).1) Φ) transV

private lemma eq_of_canonicalMOGEven_le {D₁ D₂ : Submodule (ZMod 2) (Fin 6 × F4 → ZMod 2)}
    (hcard₁ : Nat.card D₁ = 4096) (hcard₂ : Nat.card D₂ = 4096)
    (hde₁ : TauCeti.BinaryCode.IsDoublyEven D₁) (hde₂ : TauCeti.BinaryCode.IsDoublyEven D₂)
    (hmin₁ : ∀ x ∈ D₁, x ≠ 0 → 8 ≤ hammingNorm x) (hmin₂ : ∀ x ∈ D₂, x ≠ 0 → 8 ≤ hammingNorm x)
    (hcan₁ : canonicalMOGEven ≤ D₁) (hcan₂ : canonicalMOGEven ≤ D₂)
    (hcan_card : Nat.card canonicalMOGEven = 2048) : D₁ = D₂ := by
  classical
  have hdim₁ : Module.finrank (ZMod 2) D₁ = 12 := finrank_zmod2_of_card (n := 12) hcard₁
  have hdim₂ : Module.finrank (ZMod 2) D₂ = 12 := finrank_zmod2_of_card (n := 12) hcard₂
  have hdual₁ : D₁.IsSelfDual :=
    hde₁.isSelfOrthogonal.isSelfDual_of_card_le_two_mul_finrank (by simp [fintypeCard_F4, hdim₁])
  have hdual₂ : D₂.IsSelfDual :=
    hde₂.isSelfOrthogonal.isSelfDual_of_card_le_two_mul_finrank (by simp [fintypeCard_F4, hdim₂])
  have ht0_ne : tetrad 0 ≠ 0 := fun hz ↦ by have := congrFun hz (0, 0); simp [tetrad] at this
  have ht0_not₁ : tetrad 0 ∉ D₁ := fun h ↦ by
    have := hmin₁ _ h ht0_ne; rw [hammingNorm_tetrad] at this; omega
  have ht0_not₂ : tetrad 0 ∉ D₂ := fun h ↦ by
    have := hmin₂ _ h ht0_ne; rw [hammingNorm_tetrad] at this; omega
  have ht0_dual : tetrad 0 ∈ canonicalMOGEven.euclideanDual :=
    Submodule.mem_euclideanDual.mpr fun y hy ↦ by rw [dotProduct_tetrad]; exact hy.1 0
  have hcan_dim : Module.finrank (ZMod 2) canonicalMOGEven = 11 :=
    finrank_zmod2_of_card (n := 11) hcan_card
  have hdual_dim : Module.finrank (ZMod 2) canonicalMOGEven.euclideanDual = 13 := by
    have h := Submodule.finrank_add_finrank_euclideanDual canonicalMOGEven
    simp [fintypeCard_F4, hcan_dim] at h; omega
  have hsup : D₁ ⊔ Submodule.span (ZMod 2) {tetrad 0} = canonicalMOGEven.euclideanDual := by
    have hle := sup_le (hdual₁.euclideanDual_eq ▸ Submodule.euclideanDual_antitone hcan₁)
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr ht0_dual))
    have hlt : D₁ < D₁ ⊔ Submodule.span (ZMod 2) {tetrad 0} := lt_of_le_of_ne le_sup_left fun heq ↦
      ht0_not₁ (heq ▸ Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _)))
    have := Submodule.finrank_lt_finrank_of_lt hlt; have := Submodule.finrank_mono hle
    exact Submodule.eq_of_le_of_finrank_eq hle (by omega)
  have hD₂_le_D₁ : D₂ ≤ D₁ := fun x hx₂ ↦ by
    obtain ⟨d₁, hd₁, t, ht, rfl⟩ := Submodule.mem_sup.mp
      (hsup ▸ (hdual₂.euclideanDual_eq ▸ Submodule.euclideanDual_antitone hcan₂) hx₂)
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp ht
    rcases zmod2_cases c with rfl | rfl
    · simpa using hd₁
    · exfalso; rw [one_smul] at hx₂
      have hdot : d₁ ⬝ᵥ tetrad 0 = 0 :=
        (TauCeti.four_dvd_hammingNorm_add_iff ((TauCeti.BinaryCode.isDoublyEven_iff.mp hde₁) d₁ hd₁)
          (by rw [hammingNorm_tetrad])).mp ((TauCeti.BinaryCode.isDoublyEven_iff.mp hde₂) _ hx₂)
      let K : Submodule (ZMod 2) (Fin 6 × F4 → ZMod 2) := D₁ ⊓ LinearMap.ker colParity0Lin
      have hK_eq : K = canonicalMOGEven := by
        have hleK : canonicalMOGEven ≤ K := fun y hy ↦ ⟨hcan₁ hy, hy.1 0⟩
        have hltK : K < D₁ := lt_of_le_of_ne inf_le_left fun heq ↦ ht0_not₁ <| by
          rw [← hdual₁.euclideanDual_eq, Submodule.mem_euclideanDual]
          intro y hy; rw [dotProduct_tetrad]; exact (heq ▸ hy : y ∈ K).2
        have := Submodule.finrank_lt_finrank_of_lt hltK; have := Submodule.finrank_mono hleK
        exact (Submodule.eq_of_le_of_finrank_eq hleK (by omega)).symm
      have hd₁_can : d₁ ∈ canonicalMOGEven :=
        hK_eq ▸ (⟨hd₁, by change colParity d₁ 0 = 0; rwa [← dotProduct_tetrad]⟩ : d₁ ∈ K)
      have hsum := D₂.add_mem hx₂ (hcan₂ hd₁_can)
      rw [add_comm d₁, add_assoc, zmod2_add_self, add_zero] at hsum; exact ht0_not₂ hsum
  exact (Submodule.eq_of_le_of_finrank_eq hD₂_le_D₁ (by omega)).symm

/-- Every doubly-even binary linear code of length `24`, cardinality `4096`, and minimum Hamming
weight at least `8` is permutation-equivalent to `TauCeti.BinaryGolay.code`. -/
theorem exists_perm_eq_binaryGolay_of_doublyEven_minDist_eight
    (C : Submodule (ZMod 2) (Fin 24 → ZMod 2)) (hcard : Nat.card C = 4096)
    (hde : TauCeti.BinaryCode.IsDoublyEven C) (hmin : ∀ x ∈ C, x ≠ 0 → 8 ≤ hammingNorm x) :
    ∃ σ : Equiv.Perm (Fin 24),
      C.map (LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) σ).toLinearMap =
        TauCeti.BinaryGolay.code := by
  have hGmin : ∀ x ∈ TauCeti.BinaryGolay.code, x ≠ 0 → 8 ≤ hammingNorm x :=
    fun _ hx hx0 ↦ TauCeti.BinaryGolay.eight_le_hammingNorm hx hx0
  obtain ⟨e₁, he₁, hcan_card⟩ := mog_normalize C hcard hde hmin
  obtain ⟨e₂, he₂, _⟩ := mog_normalize TauCeti.BinaryGolay.code
    TauCeti.BinaryGolay.natCard_code TauCeti.BinaryGolay.isDoublyEven_code hGmin
  obtain ⟨hcard₁, hde₁, hmin₁⟩ := reindex_golay_props C e₁ hcard hde hmin
  obtain ⟨hcard₂, hde₂, hmin₂⟩ := reindex_golay_props TauCeti.BinaryGolay.code e₂
    TauCeti.BinaryGolay.natCard_code TauCeti.BinaryGolay.isDoublyEven_code hGmin
  have heq := eq_of_canonicalMOGEven_le hcard₁ hcard₂ hde₁ hde₂ hmin₁ hmin₂ he₁ he₂ hcan_card
  refine ⟨e₂.symm.trans e₁, ?_⟩
  rw [← TauCeti.reindex_def, ← TauCeti.reindex_reindex, heq, TauCeti.reindex_reindex]
  simp [TauCeti.reindex_refl]

/-- Every doubly-even binary linear code of length `24`, cardinality `4096`, and minimum Hamming
weight at least `8` is permutation-equivalent to `TauCeti.BinaryGolay.code` in the sense of
`TauCeti.IsPermutationEquivalent`. -/
theorem isPermutationEquivalent_binaryGolay_of_doublyEven_minDist_eight
    (C : Submodule (ZMod 2) (Fin 24 → ZMod 2)) (hcard : Nat.card C = 4096)
    (hde : TauCeti.BinaryCode.IsDoublyEven C) (hmin : ∀ x ∈ C, x ≠ 0 → 8 ≤ hammingNorm x) :
    TauCeti.IsPermutationEquivalent C TauCeti.BinaryGolay.code := by
  obtain ⟨σ, hσ⟩ := exists_perm_eq_binaryGolay_of_doublyEven_minDist_eight C hcard hde hmin
  exact TauCeti.isPermutationEquivalent_iff.mpr ⟨σ.symm, by simpa using hσ⟩

end

end BinaryGolayUniqueness

/-! ### Part 3: Transitivity of `Aut(BinaryGolay.code)` -/

/-- The permutation automorphism group of `TauCeti.BinaryGolay.code` acts transitively on
`Fin 24`: for every coordinate `i`, there is a permutation automorphism sending `i` to `0`. -/
theorem exists_perm_aut_binaryGolay_apply (i : Fin 24) :
    ∃ σ : Equiv.Perm (Fin 24), σ i = 0 ∧
      ∀ c ∈ TauCeti.BinaryGolay.code, (fun j ↦ c (σ j)) ∈ TauCeti.BinaryGolay.code := by
  let e := TauCeti.Sporadic.M24.golayCoordPerm
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq TauCeti.Sporadic.M24 (e.symm i) (e.symm 0)
  let h := TauCeti.Sporadic.M24.golayAdditivePermutationAutEquiv g
  refine ⟨(h : Equiv.Perm (Fin 24)), ?_, fun c hc ↦
    TauCeti.AdditiveCode.comp_symm_mem_of_mem_permutationAut (Subgroup.inv_mem _ h.2) hc⟩
  have h1 := TauCeti.Sporadic.M24.golayAdditivePermutationAutEquiv_smul_golayCoordPerm g (e.symm i)
  change (h : Equiv.Perm (Fin 24)) (e (e.symm i)) = e (g • e.symm i) at h1
  rwa [Equiv.apply_symm_apply, hg, Equiv.apply_symm_apply] at h1

/-! ### Part 4: Extended Ternary Golay `[12, 6, 6]` Uniqueness -/

section TernaryGolayUniqueness

private lemma zmod3_cases (r : ZMod 3) : r = 0 ∨ r = 1 ∨ r = 2 := by revert r; decide
private def zmod3Unit (r : ZMod 3) : ℤˣ := if r = 1 then 1 else -1
private lemma intUnit_mul_self_zmod3 (u : ℤˣ) : (u : ZMod 3) * (u : ZMod 3) = 1 := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> decide
private lemma zmod3Unit_mul_self {r : ZMod 3} (hr : r ≠ 0) : (zmod3Unit r : ZMod 3) * r = 1 := by
  rcases zmod3_cases r with rfl | rfl | rfl <;> first | exact absurd rfl hr | decide

private lemma ternary_block_symm_and_deg (B : Fin 5 → Fin 5 → ZMod 3)
    (hdiag : ∀ i, B i i = 0) (hoff : ∀ i j, i ≠ j → B i j = 1 ∨ B i j = 2)
    (hsum : ∀ i, ∑ j : Fin 5, B i j = 0)
    (hdot : ∀ i j, i ≠ j → ∑ k : Fin 5, B i k * B j k = 2) :
    (∀ i j, B i j = B j i) ∧ ∀ i, (Finset.univ.filter (fun j ↦ B i j = 1)).card = 2 := by
  have hdeg : ∀ i, (Finset.univ.filter (fun j ↦ B i j = 1)).card = 2 := fun i ↦ by
    let S₁ := Finset.univ.filter (fun j : Fin 5 ↦ B i j = 1)
    let S₂ := Finset.univ.filter (fun j : Fin 5 ↦ B i j = 2)
    have hdisj : Disjoint S₁ S₂ := Finset.disjoint_left.mpr fun j h1 h2 ↦
      absurd ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2) (by decide)
    have hunion : S₁ ∪ S₂ = Finset.univ.erase i := by
      ext j; simp only [Finset.mem_union, S₁, S₂, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_erase, and_true]
      refine ⟨fun h hji ↦ ?_, fun h ↦ hoff i j h.symm⟩
      rw [hji, hdiag] at h; rcases h with h | h <;> exact absurd h (by decide)
    have hcard4 : S₁.card + S₂.card = 4 := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion,
        Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
    have hsumZ : ((S₁.card : ZMod 3) + 2 * (S₂.card : ZMod 3)) = 0 := by
      have h0 : ∑ j : Fin 5, B i j = ∑ j ∈ S₁ ∪ S₂, B i j := by
        rw [hunion, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), hdiag, zero_add]
      rw [Finset.sum_union hdisj, Finset.sum_congr rfl (fun j hj ↦ (Finset.mem_filter.mp hj).2),
        Finset.sum_congr rfl (fun j hj ↦ (Finset.mem_filter.mp hj).2), hsum i] at h0
      simpa [mul_comm] using h0.symm
    obtain ⟨k, hk⟩ : 3 ∣ S₁.card + 2 * S₂.card := by
      rw [← ZMod.natCast_eq_zero_iff]; push_cast; exact hsumZ
    change S₁.card = 2; omega
  refine ⟨fun i j ↦ ?_, hdeg⟩
  by_cases hij : i = j
  · subst hij; rfl
  · let T : Finset (Fin 5) := (Finset.univ.erase i).erase j
    have hTne : ∀ k ∈ T, k ≠ i ∧ k ≠ j := fun k hk ↦
      ⟨(Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1, (Finset.mem_erase.mp hk).1⟩
    let M := T.filter (fun k ↦ B i k = B j k); let D := T.filter (fun k ↦ B i k ≠ B j k)
    have hMD_disj : Disjoint M D := Finset.disjoint_left.mpr fun k h1 h2 ↦
      (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
    have hMD_union : M ∪ D = T := Finset.filter_union_filter_not_eq _ _
    have hMD_card : M.card + D.card = 3 := by
      rw [← Finset.card_union_of_disjoint hMD_disj, hMD_union,
        Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩),
        Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
    have hT_dot : ∑ k ∈ T, B i k * B j k = 2 := by
      have h := hdot i j hij
      rwa [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hdiag, zero_mul, zero_add,
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩),
        hdiag, mul_zero, zero_add] at h
    have hM_mul : ∀ k ∈ M, B i k * B j k = 1 := fun k hk ↦ by
      rw [← (Finset.mem_filter.mp hk).2]
      rcases hoff i k (hTne k (Finset.mem_filter.mp hk).1).1.symm with h | h <;> rw [h] <;> decide
    have hD_props : ∀ k ∈ D, B i k * B j k = 2 ∧ B i k + B j k = 0 := fun k hk ↦ by
      have hne := hTne k (Finset.mem_filter.mp hk).1
      rcases hoff i k hne.1.symm with h1 | h1 <;> rcases hoff j k hne.2.symm with h2 | h2 <;>
        first | exact absurd (h1.trans h2.symm) (Finset.mem_filter.mp hk).2 | (rw [h1, h2]; decide)
    have hM_card : M.card = 1 := by
      have hsum_eq : ((M.card : ZMod 3) + 2 * (D.card : ZMod 3)) = 2 :=
        calc (M.card : ZMod 3) + 2 * (D.card : ZMod 3)
            = ∑ k ∈ M, B i k * B j k + ∑ k ∈ D, B i k * B j k := by
              rw [Finset.sum_congr rfl hM_mul, Finset.sum_congr rfl fun k hk ↦ (hD_props k hk).1,
                Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, mul_one, mul_comm]
          _ = 2 := by rw [← Finset.sum_union hMD_disj, hMD_union, hT_dot]
      obtain ⟨k, hk⟩ : 3 ∣ M.card + 2 * D.card + 1 := by
        rw [← ZMod.natCast_eq_zero_iff]; push_cast
        have h3 : (3 : ZMod 3) = 0 := by decide
        linear_combination hsum_eq + h3
      omega
    obtain ⟨k₀, hk₀⟩ := Finset.card_eq_one.mp hM_card
    have hk₀M : k₀ ∈ M := hk₀ ▸ Finset.mem_singleton_self k₀
    have hT_sum : ∑ k ∈ T, (B i k + B j k) = -(B i j + B j i) := by
      have hi := hsum i; have hj := hsum j
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hdiag, zero_add,
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩)] at hi
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), hdiag, zero_add,
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩),
        Finset.erase_right_comm] at hj
      rw [Finset.sum_add_distrib]; linear_combination hi + hj
    have hadd_ne : B i j + B j i ≠ 0 := fun hz ↦ by
      have h0 : ∑ k ∈ T, (B i k + B j k) = 0 := by rw [hT_sum, hz, neg_zero]
      rw [← hMD_union, Finset.sum_union hMD_disj, hk₀, Finset.sum_singleton,
        Finset.sum_eq_zero fun k hk ↦ (hD_props k hk).2, add_zero,
        ← (Finset.mem_filter.mp hk₀M).2] at h0
      rcases hoff i k₀ (hTne k₀ (Finset.mem_filter.mp hk₀M).1).1.symm with h | h <;>
        rw [h] at h0 <;> exact absurd h0 (by decide)
    rcases hoff i j hij with h1 | h1 <;> rcases hoff j i (Ne.symm hij) with h2 | h2 <;>
      first | (rw [h1, h2]; done) | exact absurd (by rw [h1, h2]; decide) hadd_ne

private lemma exists_perm_five_cycle (B : Fin 5 → Fin 5 → ZMod 3)
    (hdiag : ∀ i, B i i = 0) (hoff : ∀ i j, i ≠ j → B i j = 1 ∨ B i j = 2)
    (hsym : ∀ i j, B i j = B j i)
    (hdeg : ∀ i, (Finset.univ.filter (fun j ↦ B i j = 1)).card = 2) :
    ∃ π : Equiv.Perm (Fin 5), ∀ i j : Fin 5,
      B (π i) (π j) = if i = j then 0 else if j - i = 1 ∨ i - j = 1 then 1 else 2 := by
  let N (x : Fin 5) : Finset (Fin 5) := Finset.univ.filter (fun y ↦ B x y = 1)
  have hNcard : ∀ x, (N x).card = 2 := hdeg
  have hmemN : ∀ x y, y ∈ N x ↔ B x y = 1 := fun x y ↦ by simp [N]
  have hNir : ∀ x, x ∉ N x := fun x h ↦ by rw [hmemN, hdiag] at h; exact absurd h (by decide)
  have hNsym : ∀ {x y}, y ∈ N x ↔ x ∈ N y := fun {x y} ↦ by simp [hmemN, hsym]
  have hother : ∀ x a : Fin 5, ∃ y, y ∈ N x ∧ y ≠ a := fun x a ↦ by
    obtain ⟨y, hy⟩ := Finset.card_pos.mp (show 0 < ((N x).erase a).card by
      have := Finset.pred_card_le_card_erase (s := N x) (a := a); have := hNcard x; omega)
    exact ⟨y, (Finset.mem_erase.mp hy).2, (Finset.mem_erase.mp hy).1⟩
  have hpair : ∀ {x a b : Fin 5}, a ≠ b → a ∈ N x → b ∈ N x → N x = {a, b} :=
    fun {x a b} hab ha hb ↦ (Finset.eq_of_subset_of_card_le (fun u hu ↦ by
      rcases Finset.mem_insert.mp hu with rfl | hu
      · exact ha
      · exact (Finset.mem_singleton.mp hu) ▸ hb) (by rw [hNcard x, Finset.card_pair hab])).symm
  have hno_closed : ∀ S : Finset (Fin 5), S.card = 3 ∨ S.card = 4 →
      (∀ x ∈ S, N x ⊆ S) → False := fun S hSc hcl ↦ by
    obtain ⟨w, _, hw⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (show S.card < (Finset.univ : Finset (Fin 5)).card by simp; omega)
    have hle := Finset.card_le_card (show N w ⊆ Finset.univ \ insert w S from fun u hu ↦
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, fun h ↦ by
        rcases Finset.mem_insert.mp h with huw | huS
        · exact hNir w (huw ▸ hu)
        · exact hw (hcl u huS (hNsym.mp hu))⟩)
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
      Finset.card_insert_of_notMem hw] at hle
    have := hNcard w; omega
  let v₀ : Fin 5 := 0
  obtain ⟨v₁, h01, h10⟩ := hother v₀ v₀; obtain ⟨v₂, h12, h20⟩ := hother v₁ v₀
  have h21 : v₂ ≠ v₁ := fun h ↦ hNir v₁ (h ▸ h12)
  have hN1 : N v₁ = {v₀, v₂} := hpair h20.symm (hNsym.mp h01) h12
  have h02_not : v₂ ∉ N v₀ := fun h02 ↦
    hno_closed {v₀, v₁, v₂} (Or.inl (by
      rw [Finset.card_insert_of_notMem (by simp [h10.symm, h20.symm]), Finset.card_pair h21.symm]))
      (fun x hx u hu ↦ by
        have hN0 : N v₀ = {v₁, v₂} := hpair h21.symm h01 h02
        have hN2 : N v₂ = {v₀, v₁} := hpair h10.symm (hNsym.mp h02) (hNsym.mp h12)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
        rcases hx with rfl | rfl | rfl <;>
          (simp only [hN0, hN1, hN2, Finset.mem_insert, Finset.mem_singleton] at hu; tauto))
  obtain ⟨v₃, h23, h31⟩ := hother v₂ v₁
  have h32 : v₃ ≠ v₂ := fun h ↦ hNir v₂ (h ▸ h23)
  have h30 : v₃ ≠ v₀ := fun h ↦ h02_not (h ▸ hNsym.mp h23)
  have hN2 : N v₂ = {v₁, v₃} := hpair h31.symm (hNsym.mp h12) h23
  have h03_not : v₃ ∉ N v₀ := fun h03 ↦
    hno_closed {v₀, v₁, v₂, v₃} (Or.inr (by
      rw [Finset.card_insert_of_notMem (by simp [h10.symm, h20.symm, h30.symm]),
        Finset.card_insert_of_notMem (by simp [h21.symm, h31.symm]), Finset.card_pair h32.symm]))
      (fun x hx u hu ↦ by
        have hN0 : N v₀ = {v₁, v₃} := hpair h31.symm h01 h03
        have hN3 : N v₃ = {v₀, v₂} := hpair h20.symm (hNsym.mp h03) (hNsym.mp h23)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
        rcases hx with rfl | rfl | rfl | rfl <;>
          (simp only [hN0, hN1, hN2, hN3, Finset.mem_insert, Finset.mem_singleton] at hu; tauto))
  obtain ⟨v₄, h34, h42⟩ := hother v₃ v₂
  have h43 : v₄ ≠ v₃ := fun h ↦ hNir v₃ (h ▸ h34)
  have h40 : v₄ ≠ v₀ := fun h ↦ h03_not (h ▸ hNsym.mp h34)
  have h41 : v₄ ≠ v₁ := fun h ↦ by
    have : v₃ ∈ N v₁ := hNsym.mp (h ▸ h34); rw [hN1] at this; simp_all
  have hN3 : N v₃ = {v₂, v₄} := hpair h42.symm (hNsym.mp h23) h34
  have hN4 : N v₄ = {v₀, v₃} := by
    let R : Finset (Fin 5) := Finset.univ \ {v₁, v₂, v₄}
    have hRcard : R.card = 2 := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
        Finset.card_insert_of_notMem (by simp [h21.symm, h41.symm]), Finset.card_pair h42.symm]
    have hN4R : N v₄ = R := Finset.eq_of_subset_of_card_le (fun u hu ↦
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, fun h ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at h
        rcases h with h | h | h
        · have : v₄ ∈ N v₁ := hNsym.mp (h ▸ hu); rw [hN1] at this; simp_all
        · have : v₄ ∈ N v₂ := hNsym.mp (h ▸ hu); rw [hN2] at this; simp_all
        · exact hNir v₄ (h ▸ hu)⟩) (by rw [hRcard, hNcard v₄])
    have h03R : ({v₀, v₃} : Finset (Fin 5)) = R := Finset.eq_of_subset_of_card_le
      (show ({v₀, v₃} : Finset (Fin 5)) ⊆ R from fun u hu ↦
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, fun h ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu h
          rcases hu with rfl | rfl <;> rcases h with h | h | h <;>
            exact absurd h (by simp [h10.symm, h20.symm, h40.symm, h31, h32, h43.symm])⟩)
      (by rw [hRcard, Finset.card_pair h30.symm])
    exact hN4R.trans h03R.symm
  have hN0 : N v₀ = {v₁, v₄} := hpair h41.symm h01 (hNsym.mp (hN4 ▸ Finset.mem_insert_self v₀ {v₃}))
  let f : Fin 5 → Fin 5 := ![v₀, v₁, v₂, v₃, v₄]
  have hf_inj : Function.Injective f := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [f, h10.symm, h20.symm, h30.symm, h40.symm,
      h21.symm, h31.symm, h41.symm, h32.symm, h42.symm, h43.symm]
  let π : Equiv.Perm (Fin 5) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
  refine ⟨π, fun i j ↦ ?_⟩
  by_cases hij : i = j
  · subst hij; simp [hdiag]
  · simp only [hij, ↓reduceIte]
    have hNπ : ∀ a : Fin 5, N (π a) = {π (a + 1), π (a - 1)} := fun a ↦ by
      fin_cases a <;> simp [π, f, hN0, hN1, hN2, hN3, hN4, Finset.pair_comm]
    have hiff : B (π i) (π j) = 1 ↔ j - i = 1 ∨ i - j = 1 := by
      rw [← hmemN, hNπ, Finset.mem_insert, Finset.mem_singleton,
        π.injective.eq_iff, π.injective.eq_iff]; revert i j; decide
    by_cases hadj : j - i = 1 ∨ i - j = 1
    · simp only [hadj, ↓reduceIte]; exact hiff.mpr hadj
    · simp only [hadj, ↓reduceIte]
      exact (hoff _ _ (fun h ↦ hij (π.injective h))).resolve_left (fun h ↦ hadj (hiff.mp h))

/-- Every self-orthogonal ternary linear code of length `12`, cardinality `729`, and minimum
Hamming weight at least `6` is monomially (signed-permutation) equivalent to
`TauCeti.TernaryGolay.code`. -/
theorem exists_signedPerm_eq_ternaryGolay_of_selfOrthogonal_minDist_six
    (C : Submodule (ZMod 3) (Fin 12 → ZMod 3)) (hcard : Nat.card C = 729)
    (hself : C.IsSelfOrthogonal) (hmin : ∀ x ∈ C, x ≠ 0 → 6 ≤ hammingNorm x) :
    ∃ (u : Fin 12 → ℤˣ) (σ : Equiv.Perm (Fin 12)),
      ∀ x : Fin 12 → ZMod 3,
        x ∈ C ↔ (fun j ↦ (u j : ZMod 3) * x (σ j)) ∈ TauCeti.TernaryGolay.code := by
  classical
  have hdim : Module.finrank (ZMod 3) C = 6 := by
    have h := Module.card_eq_pow_finrank (K := ZMod 3) (V := C)
    rw [← Nat.card_eq_fintype_card, hcard, ZMod.card 3] at h
    exact (Nat.pow_right_injective (by norm_num) (show 3 ^ 6 = 3 ^ _ by omega)).symm
  obtain ⟨s, _, hs⟩ := TauCeti.exists_isInformationSet C
  have hs_card : Fintype.card s = 6 := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, hs.ncard_eq_finrank, hdim]
  have hsc_card : Fintype.card (sᶜ : Set (Fin 12)) = 6 := by
    have h := Fintype.card_subtype_compl (fun i : Fin 12 ↦ i ∈ s)
    have h1 : Fintype.card {x : Fin 12 // x ∈ s} = 6 := hs_card
    have h2 : Fintype.card (sᶜ : Set (Fin 12)) = Fintype.card {x : Fin 12 // x ∉ s} :=
      Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦ Iff.rfl)
    simp only [Fintype.card_fin] at h; omega
  let es : Fin 6 ≃ s := (Fintype.equivFinOfCardEq hs_card).symm
  let ec : Fin 6 ≃ (sᶜ : Set (Fin 12)) := (Fintype.equivFinOfCardEq hsc_card).symm
  let f0 : Fin 6 ⊕ Fin 6 → Fin 12 := Sum.elim (fun i ↦ (es i).1) (fun j ↦ (ec j).1)
  have hf0_inj : Function.Injective f0 := fun a b h ↦ by
    rcases a with i | j <;> rcases b with i' | j'
    · exact congrArg Sum.inl (es.injective (Subtype.ext h))
    · exact absurd (by change (es i).1 = (ec j').1 at h; rw [← h]; exact (es i).2) (ec j').2
    · exact absurd (by change (ec j).1 = (es i').1 at h; rw [h]; exact (es i').2) (ec j).2
    · exact congrArg Sum.inr (ec.injective (Subtype.ext h))
  have hfsL : ∀ i : Fin 6, (finSumFinEquiv (m := 6) (n := 6)).symm (i.castAdd 6) = Sum.inl i :=
    fun i ↦ by rw [← finSumFinEquiv_apply_left]; exact Equiv.symm_apply_apply _ _
  have hfsR : ∀ j : Fin 6, (finSumFinEquiv (m := 6) (n := 6)).symm (j.natAdd 6) = Sum.inr j :=
    fun j ↦ by rw [← finSumFinEquiv_apply_right]; exact Equiv.symm_apply_apply _ _
  let e0 : Equiv.Perm (Fin 12) := (finSumFinEquiv (m := 6) (n := 6)).symm.trans
    (Equiv.ofBijective f0 ((Fintype.bijective_iff_injective_and_card f0).mpr
      ⟨hf0_inj, by simp only [Fintype.card_sum, Fintype.card_fin]⟩))
  have he0_pre : e0 ⁻¹' s = Set.range (Fin.castAdd 6) := by
    ext k; refine Fin.addCases (m := 6) (n := 6) (fun i ↦ ?_) (fun j ↦ ?_) k
    · simp only [Set.mem_preimage, Set.mem_range, e0, Equiv.trans_apply, hfsL,
        Equiv.ofBijective_apply, f0, Sum.elim_inl]; exact ⟨fun _ ↦ ⟨i, rfl⟩, fun _ ↦ (es i).2⟩
    · simp only [Set.mem_preimage, Set.mem_range, e0, Equiv.trans_apply, hfsR,
        Equiv.ofBijective_apply, f0, Sum.elim_inr]
      exact ⟨fun h ↦ absurd h (ec j).2, fun ⟨i, hi⟩ ↦ by
        have := congrArg Fin.val hi; simp at this; omega⟩
  let C₁ := TauCeti.reindex C e0
  have hself₁ : C₁.IsSelfOrthogonal := Submodule.isSelfOrthogonal_iff.mpr fun x hx y hy ↦ by
    obtain ⟨x₀, hx₀, hx_eq⟩ := TauCeti.mem_reindex.mp hx
    obtain ⟨y₀, hy₀, hy_eq⟩ := TauCeti.mem_reindex.mp hy
    rw [show x ⬝ᵥ y = x₀ ⬝ᵥ y₀ from Fintype.sum_equiv e0 _ _ fun k ↦ by rw [hx_eq, hy_eq]]
    exact Submodule.isSelfOrthogonal_iff.mp hself x₀ hx₀ y₀ hy₀
  have hmin₁ : ∀ y ∈ C₁, y ≠ 0 → 6 ≤ hammingNorm y := fun y hy hy0 ↦ by
    obtain ⟨x, hx, hxy⟩ := TauCeti.mem_reindex.mp hy
    have hy_eq : y = fun k ↦ x (e0 k) := funext fun k ↦ (hxy k).symm
    rw [hy_eq, hammingNorm_comp_equiv]
    exact hmin x hx fun hz ↦ hy0 (by rw [hy_eq]; ext k; simp [hz])
  have hs₁ : TauCeti.IsInformationSet C₁ (Set.range (Fin.castAdd 6)) := he0_pre ▸ hs.reindex e0
  let g (i : Fin 6) : C₁ := hs₁.equiv.symm fun k ↦ if k.1 = i.castAdd 6 then 1 else 0
  have hg_left : ∀ i k : Fin 6, (g i).1 (k.castAdd 6) = if k = i then 1 else 0 := fun i k ↦ by
    simpa [(Fin.castAdd_injective 6 6).eq_iff] using
      hs₁.equiv_symm_apply (fun m : Set.range (Fin.castAdd 6) ↦
        if m.1 = i.castAdd 6 then (1 : ZMod 3) else 0) ⟨k.castAdd 6, ⟨k, rfl⟩⟩
  let A (i j : Fin 6) : ZMod 3 := (g i).1 (j.natAdd 6)
  have hC₁_mem : ∀ y : Fin 12 → ZMod 3,
      y ∈ C₁ ↔ ∀ j : Fin 6, y (j.natAdd 6) = ∑ i : Fin 6, y (i.castAdd 6) * A i j := fun y ↦ by
    let z : C₁ := ∑ i : Fin 6, y (i.castAdd 6) • g i
    have hzL : ∀ k : Fin 6, z.1 (k.castAdd 6) = y (k.castAdd 6) := fun k ↦ by
      change (∑ i : Fin 6, y (i.castAdd 6) • (g i).1) (k.castAdd 6) = _; simp [hg_left]
    have hzR : ∀ j : Fin 6, z.1 (j.natAdd 6) = ∑ i : Fin 6, y (i.castAdd 6) * A i j := fun j ↦ by
      change (∑ i : Fin 6, y (i.castAdd 6) • (g i).1) (j.natAdd 6) = _; simp [A]
    refine ⟨fun hy j ↦ (hzR j).symm ▸ congrFun (congrArg Subtype.val
      (hs₁.ext (x := ⟨y, hy⟩) (y := z) fun ⟨_, ⟨k, rfl⟩⟩ ↦ (hzL k).symm)) (j.natAdd 6),
      fun h ↦ ?_⟩
    exact (show y = z.1 by
      ext k; refine Fin.addCases (m := 6) (n := 6) (fun i ↦ (hzL i).symm)
        (fun j ↦ (h j).trans (hzR j).symm) k) ▸ z.2
  have h3z : (3 : ZMod 3) = 0 := by decide
  have hdot_A : ∀ i₁ i₂ : Fin 6, ∑ j : Fin 6, A i₁ j * A i₂ j = if i₁ = i₂ then 2 else 0 :=
    fun i₁ i₂ ↦ by
      have h0 : ∑ k : Fin (6 + 6), (g i₁).1 k * (g i₂).1 k = 0 :=
        Submodule.isSelfOrthogonal_iff.mp hself₁ _ (g i₁).2 _ (g i₂).2
      rw [Fin.sum_univ_add, show ∑ k : Fin 6, (g i₁).1 (k.castAdd 6) * (g i₂).1 (k.castAdd 6) =
          if i₁ = i₂ then 1 else 0 by
        simp only [hg_left]; rw [Finset.sum_eq_single i₁ (fun k _ hki ↦ by simp [hki])
          (fun h ↦ absurd (Finset.mem_univ i₁) h)]; by_cases h : i₁ = i₂ <;> simp [h]] at h0
      by_cases h : i₁ = i₂
      · simp only [h, ↓reduceIte] at h0 ⊢; linear_combination h0 - h3z
      · simpa [h, A] using h0
  have hwt_split : ∀ x : Fin 12 → ZMod 3,
      hammingNorm x = hammingNorm (fun i : Fin 6 ↦ x (i.castAdd 6)) +
        hammingNorm (fun j : Fin 6 ↦ x (j.natAdd 6)) := fun x ↦ by
    simp only [hammingNorm, Finset.card_filter]
    exact Fin.sum_univ_add (a := 6) (b := 6) (fun k ↦ if x k ≠ 0 then 1 else 0)
  have hex_z : ∀ i : Fin 6, ∃ z : Fin 6, ∀ j : Fin 6, A i j = 0 ↔ j = z := fun i ↦ by
    have hL : hammingNorm (fun k : Fin 6 ↦ (g i).1 (k.castAdd 6)) = 1 := by
      rw [hammingNorm, show (Finset.univ.filter fun k : Fin 6 ↦ (g i).1 (k.castAdd 6) ≠ 0) = {i}
        by ext k; simp [hg_left], Finset.card_singleton]
    have h6 := hmin₁ _ (g i).2 fun hz ↦ by simpa [hg_left] using congrFun hz (i.castAdd 6)
    have h3 := TauCeti.three_dvd_hammingNorm_of_isSelfOrthogonal hself₁ (g i).2
    have hle6 : hammingNorm (A i) ≤ 6 := (Finset.card_le_univ _).trans (by simp)
    rw [hwt_split, hL] at h6 h3
    change 6 ≤ 1 + hammingNorm (A i) at h6; change 3 ∣ 1 + hammingNorm (A i) at h3
    rcases h3 with ⟨k, hk⟩; have hwt5 : hammingNorm (A i) = 5 := by omega
    have hcard1 : (Finset.univ.filter (fun j : Fin 6 ↦ A i j = 0)).card = 1 := by
      have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin 6)))
        (p := fun j ↦ A i j = 0)
      simp only [hammingNorm, ne_eq, Finset.card_univ, Fintype.card_fin] at h hwt5; omega
    obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hcard1
    exact ⟨z, fun j ↦ by simpa [Finset.mem_filter,
      Finset.mem_singleton] using Finset.ext_iff.mp hz j⟩
  choose z hz using hex_z
  have hz_inj : Function.Injective z := fun i₁ i₂ hzeq ↦ by_contra fun hne ↦ by
    let T := (Finset.univ : Finset (Fin 6)).erase (z i₁)
    let Sp := T.filter (fun j ↦ A i₁ j = A i₂ j); let Sm := T.filter (fun j ↦ A i₁ j ≠ A i₂ j)
    have hSpSm_disj : Disjoint Sp Sm := Finset.disjoint_left.mpr fun j h1 h2 ↦
      (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
    have hcard5 : Sp.card + Sm.card = 5 := by
      rw [← Finset.card_union_of_disjoint hSpSm_disj, Finset.filter_union_filter_not_eq,
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    have hbound : ∀ (w : Fin 12 → ZMod 3), w ∈ C₁ →
        (∀ k : Fin 6, w (k.castAdd 6) ≠ 0 → k = i₁ ∨ k = i₂) → w (i₁.castAdd 6) ≠ 0 →
        3 ≤ (T.filter (fun j ↦ w (j.natAdd 6) = 0)).card → w (z i₁ |>.natAdd 6) = 0 → False :=
      fun w hw hL hw1 h3 hz0 ↦ by
        have hL2 : hammingNorm (fun k : Fin 6 ↦ w (k.castAdd 6)) ≤ 2 :=
          (Finset.card_le_card (t := ({i₁, i₂} : Finset (Fin 6))) fun k hk ↦ by
            rcases hL k (Finset.mem_filter.mp hk).2 with rfl | rfl <;> simp).trans
            (by rw [Finset.card_pair hne])
        have hR2 : hammingNorm (fun j : Fin 6 ↦ w (j.natAdd 6)) ≤ 2 := by
          let Z0 := insert (z i₁) (T.filter (fun j ↦ w (j.natAdd 6) = 0))
          have hZ4 : 4 ≤ Z0.card := by
            have := Finset.card_insert_of_notMem (a := z i₁)
              (s := T.filter (fun j ↦ w (j.natAdd 6) = 0))
              (fun h ↦ (Finset.mem_erase.mp (Finset.mem_filter.mp h).1).1 rfl)
            change Z0.card = _ + 1 at this; omega
          have hle := Finset.card_le_card (show Finset.univ.filter (fun j : Fin 6 ↦
              w (j.natAdd 6) ≠ 0) ⊆ Finset.univ \ Z0 from fun j hj ↦
            Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, fun hjZ ↦ by
              rcases Finset.mem_insert.mp hjZ with rfl | hjZ
              · exact (Finset.mem_filter.mp hj).2 hz0
              · exact (Finset.mem_filter.mp hj).2 (Finset.mem_filter.mp hjZ).2⟩)
          rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin] at hle
          simpa [hammingNorm] using hle.trans (by omega)
        have h6 := hmin₁ w hw (fun h ↦ hw1 (congrFun h (i₁.castAdd 6)))
        rw [hwt_split] at h6; omega
    have hz10 : A i₁ (z i₁) = 0 := (hz i₁ (z i₁)).mpr rfl
    have hz20 : A i₂ (z i₁) = 0 := (hz i₂ (z i₁)).mpr hzeq
    by_cases h3 : 3 ≤ Sp.card
    · refine hbound ((g i₁).1 - (g i₂).1) (C₁.sub_mem (g i₁).2 (g i₂).2)
        (fun k hk ↦ by_contra fun hnot ↦ hk (by push Not at hnot; simp [hg_left, hnot.1, hnot.2]))
        (by simp [hg_left, hne])
        (h3.trans (Finset.card_le_card fun j hj ↦ Finset.mem_filter.mpr
          ⟨(Finset.mem_filter.mp hj).1, sub_eq_zero.mpr (Finset.mem_filter.mp hj).2⟩))
        (by change A i₁ (z i₁) - A i₂ (z i₁) = 0; simp [hz10, hz20])
    · refine hbound ((g i₁).1 + (g i₂).1) (C₁.add_mem (g i₁).2 (g i₂).2)
        (fun k hk ↦ by_contra fun hnot ↦ hk (by push Not at hnot; simp [hg_left, hnot.1, hnot.2]))
        (by simp [hg_left, hne]) ?_ (by change A i₁ (z i₁) + A i₂ (z i₁) = 0; simp [hz10, hz20])
      refine (by omega : 3 ≤ Sm.card).trans (Finset.card_le_card fun j hj ↦ Finset.mem_filter.mpr
        ⟨(Finset.mem_filter.mp hj).1, ?_⟩)
      have hj1 : A i₁ j ≠ 0 := fun h ↦
        (Finset.mem_erase.mp (Finset.mem_filter.mp hj).1).1 ((hz i₁ j).mp h)
      have hj2 : A i₂ j ≠ 0 := fun h ↦
        (Finset.mem_erase.mp (Finset.mem_filter.mp hj).1).1 (hzeq ▸ (hz i₂ j).mp h)
      have hjne := (Finset.mem_filter.mp hj).2; change A i₁ j + A i₂ j = 0
      rcases zmod3_cases (A i₁ j) with h1 | h1 | h1 <;>
        rcases zmod3_cases (A i₂ j) with h2 | h2 | h2 <;>
        (rw [h1] at hj1 hjne ⊢; rw [h2] at hj2 hjne ⊢) <;>
        first | exact absurd rfl hj1 | exact absurd rfl hj2 | exact absurd rfl hjne | decide
  let τ : Equiv.Perm (Fin 6) := Equiv.ofBijective z (Finite.injective_iff_bijective.mp hz_inj)
  let A₁ (i j : Fin 6) : ZMod 3 := A i (τ j)
  have hA₁_zero : ∀ i j, A₁ i j = 0 ↔ i = j := fun i j ↦ by
    change A i (z j) = 0 ↔ i = j; rw [hz i, hz_inj.eq_iff, eq_comm]
  let r (i : Fin 6) : ℤˣ := if i = 0 then 1 else zmod3Unit (A₁ i 0)
  let d (j : Fin 6) : ℤˣ := if j = 0 then 1 else zmod3Unit (A₁ 0 j)
  let A₂ (i j : Fin 6) : ZMod 3 := (r i : ZMod 3) * A₁ i j * (d j : ZMod 3)
  have hunit_ne0 : ∀ u : ℤˣ, (u : ZMod 3) ≠ 0 := fun u h ↦ by
    have := intUnit_mul_self_zmod3 u; rw [h, zero_mul] at this; exact absurd this (by decide)
  have hA₂_zero : ∀ i j, A₂ i j = 0 ↔ i = j := fun _ _ ↦ by
    simp [A₂, mul_eq_zero, hunit_ne0, hA₁_zero]
  have hA₂_row0 : ∀ j : Fin 6, j ≠ 0 → A₂ 0 j = 1 := fun j hj ↦ by
    simp only [A₂, r, d, ↓reduceIte, hj, Units.val_one, Int.cast_one, one_mul, mul_comm (A₁ 0 j)]
    exact zmod3Unit_mul_self fun h ↦ hj ((hA₁_zero 0 j).mp h).symm
  have hA₂_col0 : ∀ i : Fin 6, i ≠ 0 → A₂ i 0 = 1 := fun i hi ↦ by
    simp only [A₂, r, d, hi, ↓reduceIte, Units.val_one, Int.cast_one, mul_one]
    exact zmod3Unit_mul_self fun h ↦ hi ((hA₁_zero i 0).mp h)
  have hA₂_dot : ∀ i₁ i₂ : Fin 6, i₁ ≠ i₂ → ∑ j : Fin 6, A₂ i₁ j * A₂ i₂ j = 0 :=
    fun i₁ i₂ hne ↦ by
      rw [Finset.sum_congr rfl fun j _ ↦ show A₂ i₁ j * A₂ i₂ j =
          (r i₁ : ZMod 3) * (r i₂ : ZMod 3) * (A₁ i₁ j * A₁ i₂ j) from
        calc _ = (r i₁ : ZMod 3) * (r i₂ : ZMod 3) * (A₁ i₁ j * A₁ i₂ j) *
                ((d j : ZMod 3) * (d j : ZMod 3)) := by simp only [A₂]; ring
          _ = _ := by rw [intUnit_mul_self_zmod3, mul_one],
        ← Finset.mul_sum, (Fintype.sum_equiv τ _ _ fun _ ↦ rfl).trans (hdot_A i₁ i₂)]; simp [hne]
  let B (i j : Fin 5) : ZMod 3 := A₂ i.succ j.succ
  have hB_diag : ∀ i, B i i = 0 := fun i ↦ (hA₂_zero i.succ i.succ).mpr rfl
  have hB_off : ∀ i j, i ≠ j → B i j = 1 ∨ B i j = 2 := fun i j hij ↦
    (zmod3_cases (B i j)).resolve_left fun h ↦ hij (Fin.succ_injective _ ((hA₂_zero _ _).mp h))
  obtain ⟨hB_sym, hB_deg⟩ := ternary_block_symm_and_deg B hB_diag hB_off
    (fun i ↦ by
      have h := hA₂_dot 0 i.succ (Fin.succ_ne_zero i).symm
      rw [Fin.sum_univ_succ, (hA₂_zero 0 0).mpr rfl, zero_mul, zero_add] at h
      simpa [B, hA₂_row0 _ (Fin.succ_ne_zero _)] using h)
    (fun i j hij ↦ by
      have h := hA₂_dot i.succ j.succ fun heq ↦ hij (Fin.succ_injective _ heq)
      rw [Fin.sum_univ_succ, hA₂_col0 _ (Fin.succ_ne_zero i), hA₂_col0 _ (Fin.succ_ne_zero j),
        one_mul] at h; linear_combination h - h3z)
  obtain ⟨π, hπ⟩ := exists_perm_five_cycle B hB_diag hB_off hB_sym hB_deg
  let π₆ : Equiv.Perm (Fin 6) :=
    { toFun := Fin.cases 0 (fun i ↦ (π i).succ), invFun := Fin.cases 0 (fun i ↦ (π.symm i).succ)
      left_inv := fun i ↦ Fin.cases rfl (fun _ ↦ by simp) i
      right_inv := fun i ↦ Fin.cases rfl (fun _ ↦ by simp) i }
  have hM_eq : ∀ i j : Fin 6,
      A₂ (π₆ i) (π₆ j) = TauCeti.TernaryGolay.generator i (j.natAdd 6) := fun i j ↦ by
    rw [TauCeti.TernaryGolay.generator_def]
    refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j
    · simp [π₆, (hA₂_zero 0 0).mpr rfl]
    · simp only [π₆, Equiv.coe_fn_mk, Fin.cases_zero, Fin.cases_succ,
        hA₂_row0 _ (Fin.succ_ne_zero _)]; fin_cases j' <;> decide
    · simp only [π₆, Equiv.coe_fn_mk, Fin.cases_zero, Fin.cases_succ,
        hA₂_col0 _ (Fin.succ_ne_zero _)]; fin_cases i' <;> decide
    · change B (π i') (π j') = _; rw [hπ i' j']; fin_cases i' <;> fin_cases j' <;> decide
  let e1 : Equiv.Perm (Fin (6 + 6)) := (finSumFinEquiv (m := 6) (n := 6)).symm.trans
    ((Equiv.sumCongr π₆ (π₆.trans τ)).trans (finSumFinEquiv (m := 6) (n := 6)))
  let u : Fin 12 → ℤˣ := fun k ↦ Fin.addCases (m := 6) (n := 6) (motive := fun _ ↦ ℤˣ)
    (fun i ↦ r (π₆ i)) (fun j ↦ d (π₆ j)) k
  refine ⟨u, e1.trans e0, fun x ↦ ?_⟩
  let y : Fin 12 → ZMod 3 := fun k ↦ x (e0 k)
  let w : Fin 12 → ZMod 3 := fun k ↦ (u k : ZMod 3) * x (e0 (e1 k))
  have hwL : ∀ i : Fin 6, w (i.castAdd 6) = (r (π₆ i) : ZMod 3) * y ((π₆ i).castAdd 6) :=
    fun i ↦ by simp only [w, y, u, e1, Equiv.trans_apply, hfsL, Equiv.sumCongr_apply, Sum.map_inl,
      finSumFinEquiv_apply_left, Fin.addCases_left]
  have hwR : ∀ j : Fin 6, w (j.natAdd 6) = (d (π₆ j) : ZMod 3) * y ((τ (π₆ j)).natAdd 6) :=
    fun j ↦ by simp only [w, y, u, e1, Equiv.trans_apply, hfsR, Equiv.sumCongr_apply, Sum.map_inr,
      finSumFinEquiv_apply_right, Fin.addCases_right]
  have hcode_iff : w ∈ TauCeti.TernaryGolay.code ↔ ∀ j : Fin 6, w (j.natAdd 6) =
        ∑ i : Fin 6, w (i.castAdd 6) * TauCeti.TernaryGolay.generator i (j.natAdd 6) := by
    rw [TauCeti.TernaryGolay.mem_code_iff]
    refine ⟨fun ⟨a, ha⟩ j ↦ ?_, fun h ↦ ⟨fun i ↦ w (i.castAdd 6), by
      ext k; exact Fin.addCases (m := 6) (n := 6)
        (fun i ↦ TauCeti.TernaryGolay.vecMul_generator_castAdd _ i) (fun j ↦ (h j).symm) k⟩⟩
    have ha' : ∀ i : Fin 6, a i = w (i.castAdd 6) := fun i ↦ by
      rw [← TauCeti.TernaryGolay.vecMul_generator_castAdd a i, ha]
    rw [← congrFun ha (j.natAdd 6)]; simp [Matrix.vecMul, dotProduct, ha']
  have hx_C₁ : x ∈ C ↔ y ∈ C₁ := ⟨fun hx ↦ TauCeti.mem_reindex.mpr ⟨x, hx, fun _ ↦ rfl⟩,
    fun hy ↦ by
      obtain ⟨x', hx', hxy⟩ := TauCeti.mem_reindex.mp hy
      exact (funext fun k ↦ by have := hxy (e0.symm k); simp [y] at this; exact this.symm) ▸ hx'⟩
  rw [hx_C₁, hC₁_mem y]; change _ ↔ w ∈ TauCeti.TernaryGolay.code; rw [hcode_iff]
  have hsum_eq : ∀ j : Fin 6,
      ∑ i : Fin 6, w (i.castAdd 6) * TauCeti.TernaryGolay.generator i (j.natAdd 6) =
        (d (π₆ j) : ZMod 3) * ∑ i : Fin 6, y (i.castAdd 6) * A i (τ (π₆ j)) := fun j ↦ by
    rw [Finset.sum_congr rfl fun i _ ↦ show w (i.castAdd 6) *
        TauCeti.TernaryGolay.generator i (j.natAdd 6) =
        (d (π₆ j) : ZMod 3) * (y ((π₆ i).castAdd 6) * A (π₆ i) (τ (π₆ j))) from
      calc _ = ((r (π₆ i) : ZMod 3) * (r (π₆ i) : ZMod 3)) *
              ((d (π₆ j) : ZMod 3) * (y ((π₆ i).castAdd 6) * A (π₆ i) (τ (π₆ j)))) := by
            rw [hwL i, ← hM_eq i j]; simp only [A₂, A₁]; ring
        _ = _ := by rw [intUnit_mul_self_zmod3, one_mul], ← Finset.mul_sum]
    congr 1; exact Fintype.sum_equiv π₆ _ _ fun _ ↦ rfl
  refine ⟨fun hy j ↦ by rw [hwR j, hsum_eq j, hy (τ (π₆ j))], fun hw j ↦ ?_⟩
  have h := hw (π₆.symm (τ.symm j))
  rw [hwR, hsum_eq, Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h
  simpa [← mul_assoc, intUnit_mul_self_zmod3] using congrArg ((d (τ.symm j) : ZMod 3) * ·) h
end TernaryGolayUniqueness
end PaperLib.CodingTheory
