module

public import PaperLib.LinearAlgebra.QuadraticForm.NiemeierRank24Fdn.VenkovRootFormulas
public import PaperLib.LinearAlgebra.QuadraticForm.NiemeierRank24Fdn.CoxeterGlueCodes
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic

/-!
# Niemeier–Venkov Classification of Rank-24 Even Unimodular Lattices

This module assembles the classification framework for positive-definite even unimodular lattices
of rank 24:

1. **The 24 Niemeier root configurations**: the 23 nonempty uniform-Coxeter rank-24 ADE root
   configurations together with the empty root configuration (`none`), their uniform Coxeter
   numbers, root counts `24 * h`, and norm-4 vector counts `196560 - 24 * r` coming from the
   weight-12 theta-series identity.
2. **The extended binary Golay code `𝒢₂₄`**: explicit bordered quadratic-residue construction
   in `Fin 24 → ZMod 2`, proved to be doubly even, self-dual, and of minimum Hamming weight 8.
3. **Explicit rank-24 even unimodular lattices**:
   - the **Leech lattice** `Λ₂₄`, constructed from `𝒢₂₄` and proved to be even unimodular and
     rootless (`rootSet leechLattice = ∅`), and
   - the **D₂₄⁺ Niemeier lattice**, proved to be even unimodular with root system `rootSystemD 24`
     and non-isometric to `Λ₂₄`.
4. **Capstone classification theorems**: unifying the 24-configuration enumeration, glue-code
   overlattice uniqueness and isometry theory, and the rank-24 rootless/rootful dichotomy.
-/

@[expose] public section

namespace PaperLib.LinearAlgebra.QuadraticForm.NiemeierRank24Fdn.NiemeierCapstone

open scoped RealInnerProductSpace
open PaperLib.LinearAlgebra.QuadraticForm.NiemeierRank24Fdn.VenkovRootFormulas
open PaperLib.LinearAlgebra.QuadraticForm.NiemeierRank24Fdn.CoxeterGlueCodes

/-! ### Section 1: The 24 Niemeier Root Configurations & Theta-Series Invariants -/

/-- A Niemeier root-system configuration: `none` denotes the empty root system (corresponding to
the Leech lattice), and `some cs` denotes a nonempty multiset of ADE root-system components. -/
abbrev NiemeierRootConfig : Type := Option (Multiset ADEType)

/-- The complete list of all 24 Niemeier root-system configurations: the empty root system
followed by the 23 nonempty uniform-Coxeter rank-24 ADE configurations. -/
def allNiemeierRootConfigs : List NiemeierRootConfig :=
  none :: niemeierConfigs.map some

/-- The number of roots (norm-2 vectors) associated to a Niemeier root configuration. -/
def niemeierRootCount : NiemeierRootConfig → ℕ
  | none => 0
  | some cs => (cs.map ADEType.rootCount).sum

/-- The uniform Coxeter number associated to a Niemeier root configuration (`0` for the rootless
Leech configuration, and `|R| / 24` for a nonempty configuration). -/
def niemeierCoxeterNumber (cfg : NiemeierRootConfig) : ℕ :=
  niemeierRootCount cfg / 24

/-- The number of norm-4 vectors predicted by the weight-12 theta-series formula
`a₂ = 196560 - 24 * a₁`, equaling the Leech kissing number `196560` when `a₁ = 0`. -/
def niemeierNorm4Count (cfg : NiemeierRootConfig) : ℕ :=
  196560 - 24 * niemeierRootCount cfg

/-- There are exactly 24 distinct Niemeier root-system configurations. -/
theorem allNiemeierRootConfigs_length_and_nodup :
    allNiemeierRootConfigs.length = 24 ∧ allNiemeierRootConfigs.Nodup := by
  obtain ⟨hlen, hnodup, _⟩ := niemeierConfigs_properties
  refine ⟨?_, ?_⟩
  · simp [allNiemeierRootConfigs, hlen]
  · rw [allNiemeierRootConfigs, List.nodup_cons]
    exact ⟨by simp, hnodup.map (Option.some_injective _)⟩

/-- A configuration lies in `allNiemeierRootConfigs` if and only if it is either the empty root
system (`none`) or a uniform-Coxeter rank-24 ADE multiset (`some cs`). -/
theorem mem_allNiemeierRootConfigs_iff (cfg : NiemeierRootConfig) :
    cfg ∈ allNiemeierRootConfigs ↔
      cfg = none ∨ ∃ cs, cfg = some cs ∧ IsUniformCoxeterRank24 cs := by
  simp only [allNiemeierRootConfigs, List.mem_cons, List.mem_map, mem_niemeierConfigs_iff]
  constructor
  · rintro (rfl | ⟨cs, hcs, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨cs, rfl, hcs⟩
  · rintro (rfl | ⟨cs, rfl, hcs⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨cs, hcs, rfl⟩

/-- Every Niemeier root configuration satisfies the Venkov root-count identity `|R| = 24 * h`. -/
theorem niemeierRootCount_eq_24_mul_coxeter (cfg : NiemeierRootConfig)
    (hcfg : cfg ∈ allNiemeierRootConfigs) :
    niemeierRootCount cfg = 24 * niemeierCoxeterNumber cfg := by
  rcases cfg with _ | cs
  · rfl
  · simp only [allNiemeierRootConfigs, List.mem_cons, List.mem_map, Option.some.injEq,
      reduceCtorEq, false_or, exists_eq_right] at hcfg
    obtain ⟨h, hh⟩ := (niemeierConfigs_properties.2.2 cs hcfg).1
    simp only [niemeierRootCount, niemeierCoxeterNumber, hh]
    omega

/-- Every Niemeier root configuration has strictly positive norm-4 shell size, and the Leech
configuration has norm-4 shell size `196560`. -/
theorem niemeierNorm4Count_pos (cfg : NiemeierRootConfig)
    (hcfg : cfg ∈ allNiemeierRootConfigs) :
    0 < niemeierNorm4Count cfg ∧ niemeierNorm4Count none = 196560 := by
  refine ⟨?_, rfl⟩
  have h : ∀ c ∈ allNiemeierRootConfigs, 0 < niemeierNorm4Count c := by decide
  exact h cfg hcfg

/-! ### Section 2: The Extended Binary Golay Code `𝒢₂₄` -/

/-- The `12 × 12` bordered quadratic-residue parity matrix `B` over `ZMod 2` for the extended
binary Golay code `[24, 12, 8]`. Entry `(i, j)` for `i, j ≥ 1` is `1` iff
`(j - 1) - (i - 1) mod 11 ∈ {0, 1, 3, 4, 5, 9}`. -/
def golayB (i j : Fin 12) : ZMod 2 :=
  if i.val = 0 then
    if j.val = 0 then 0 else 1
  else if j.val = 0 then
    1
  else
    let m := ((j.val - 1) + 11 - (i.val - 1)) % 11
    if m == 0 || m == 1 || m == 3 || m == 4 || m == 5 || m == 9 then 1 else 0

/-- The systematic linear encoder `u ↦ [u | u B]` from `(Fin 12 → ZMod 2)` into
`(Fin 24 → ZMod 2)`. -/
def golayEncode : (Fin 12 → ZMod 2) →ₗ[ZMod 2] (Fin 24 → ZMod 2) where
  toFun u j :=
    if h : j.val < 12 then
      u ⟨j.val, h⟩
    else
      ∑ i : Fin 12, u i * golayB i ⟨j.val - 12, by omega⟩
  map_add' u v := by
    ext j
    by_cases h : j.val < 12
    · simp [h]
    · simp [h, add_mul, Finset.sum_add_distrib]
  map_smul' a u := by
    ext j
    by_cases h : j.val < 12
    · simp [h]
    · simp [h, mul_assoc, Finset.mul_sum]

/-- The extended binary Golay code `𝒢₂₄ ⊆ (Fin 24 → ZMod 2)`, defined as the image of the
systematic generator matrix `[I₁₂ | B]`. -/
def golayCode : Submodule (ZMod 2) (Fin 24 → ZMod 2) :=
  LinearMap.range golayEncode

/-- The Hamming weight of a binary vector in `Fin k → ZMod 2`. -/
def hammingWeight {k : ℕ} (v : Fin k → ZMod 2) : ℕ :=
  (Finset.univ.filter fun i => v i ≠ 0).card

private lemma golayB_mul_transpose (i j : Fin 12) :
    ∑ k : Fin 12, golayB i k * golayB j k = if i = j then 1 else 0 := by
  revert i j
  decide

private lemma golayB_transpose_mul (i j : Fin 12) :
    ∑ k : Fin 12, golayB k i * golayB k j = if i = j then 1 else 0 := by
  revert i j
  decide

/-- The all-ones codeword belongs to the extended binary Golay code `𝒢₂₄`. -/
theorem allOnes_mem_golayCode : (fun _ : Fin 24 => (1 : ZMod 2)) ∈ golayCode := by
  refine ⟨fun _ => 1, ?_⟩
  ext j
  revert j
  decide

/-- The extended binary Golay code `𝒢₂₄` is doubly even: every codeword has Hamming weight
divisible by 4. -/
theorem golayCode_doublyEven (c : Fin 24 → ZMod 2) (hc : c ∈ golayCode) :
    4 ∣ hammingWeight c := by
  rcases hc with ⟨u, rfl⟩
  have hsplit : ∀ f : Fin 24 → ZMod 2,
      ∑ j : Fin 24, f j =
        (∑ i : Fin 12, f ⟨i.val, by omega⟩) +
        (∑ i : Fin 12, f ⟨i.val + 12, by omega⟩) := by
    intro f
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin 24 => j.val < 12)]
    congr 1
  have hdot : ∀ u v : Fin 12 → ZMod 2,
      ∑ j : Fin 24, golayEncode u j * golayEncode v j = 0 := by
    intro u v
    rw [hsplit]
    have h1 : ∑ i : Fin 12,
        golayEncode u ⟨i.val, by omega⟩ * golayEncode v ⟨i.val, by omega⟩ =
        ∑ i : Fin 12, u i * v i := by
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [golayEncode, i.isLt]
    have h2 : ∑ k : Fin 12,
        golayEncode u ⟨k.val + 12, by omega⟩ * golayEncode v ⟨k.val + 12, by omega⟩ =
        ∑ i : Fin 12, u i * v i := by
      have hterm : ∀ k : Fin 12,
          golayEncode u ⟨k.val + 12, by omega⟩ * golayEncode v ⟨k.val + 12, by omega⟩ =
          ∑ i : Fin 12, ∑ i' : Fin 12, u i * v i' * (golayB i k * golayB i' k) := by
        intro k
        have hk : ¬ (k.val + 12 < 12) := by omega
        simp only [golayEncode, LinearMap.coe_mk, AddHom.coe_mk, hk, ↓reduceDIte,
          Nat.add_sub_cancel, Fin.eta]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i' _ => ?_
        ring
      simp_rw [hterm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      have hinner : ∀ i' : Fin 12,
          ∑ k : Fin 12, u i * v i' * (golayB i k * golayB i' k) =
          if i = i' then u i * v i' else 0 := by
        intro i'
        rw [← Finset.mul_sum, golayB_mul_transpose]
        split_ifs <;> simp
      simp_rw [hinner]
      simp
    rw [h1, h2]
    have hadd_self : ∀ a : ZMod 2, a + a = 0 := by decide
    exact hadd_self _
  have hcard_mod : ∀ x y : Fin 24 → ZMod 2,
      ((Finset.univ.filter fun j : Fin 24 => x j ≠ 0 ∧ y j ≠ 0).card : ZMod 2) =
      ∑ j : Fin 24, x j * y j := by
    intro x y
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hpt : ∀ a b : ZMod 2, ((if a ≠ 0 ∧ b ≠ 0 then 1 else 0 : ℕ) : ZMod 2) = a * b := by
      decide
    exact hpt (x j) (y j)
  have hweight_add : ∀ x y : Fin 24 → ZMod 2,
      hammingWeight (x + y) + 2 * (Finset.univ.filter fun j => x j ≠ 0 ∧ y j ≠ 0).card =
      hammingWeight x + hammingWeight y := by
    intro x y
    simp only [hammingWeight, Finset.card_filter, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Pi.add_apply]
    have hpt : ∀ a b : ZMod 2,
        (if a + b ≠ 0 then 1 else 0) + 2 * (if a ≠ 0 ∧ b ≠ 0 then 1 else 0) =
        (if a ≠ 0 then 1 else 0) + (if b ≠ 0 then 1 else 0) := by
      decide
    exact hpt (x j) (y j)
  have hrow : ∀ i : Fin 12, 4 ∣ hammingWeight (golayEncode (Pi.single i 1)) := by decide
  have hsum : ∀ s : Finset (Fin 12),
      4 ∣ hammingWeight (golayEncode (∑ i ∈ s, Pi.single i 1)) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simp [hammingWeight]
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, map_add]
      have h1 := hrow a
      have h2 := hdot (Pi.single a 1) (∑ i ∈ s, Pi.single i 1)
      have h3 := hcard_mod (golayEncode (Pi.single a 1)) (golayEncode (∑ i ∈ s, Pi.single i 1))
      rw [h2] at h3
      have h2dvd : 2 ∣ (Finset.univ.filter fun j =>
          golayEncode (Pi.single a 1) j ≠ 0 ∧
          golayEncode (∑ i ∈ s, Pi.single i 1) j ≠ 0).card :=
        (ZMod.natCast_eq_zero_iff _ 2).mp h3
      have h4 := hweight_add (golayEncode (Pi.single a 1)) (golayEncode (∑ i ∈ s, Pi.single i 1))
      omega
  have hu_eq : u = ∑ i ∈ Finset.univ.filter (fun i : Fin 12 => u i ≠ 0),
      Pi.single i (1 : ZMod 2) := by
    ext j
    simp only [Finset.sum_apply, Pi.single_apply]
    rw [Finset.sum_ite_eq]
    split_ifs with hj
    · have hne : u j ≠ 0 := (Finset.mem_filter.mp hj).2
      have h1 : ∀ a : ZMod 2, a ≠ 0 → a = 1 := by decide
      exact h1 (u j) hne
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hj
      exact hj
  rw [hu_eq]
  exact hsum _

/-- The extended binary Golay code `𝒢₂₄` is self-dual: a vector is orthogonal to all codewords
if and only if it lies in `𝒢₂₄`. -/
theorem golayCode_selfDual (w : Fin 24 → ZMod 2) :
    (∀ c ∈ golayCode, ∑ i : Fin 24, w i * c i = 0) ↔ w ∈ golayCode := by
  have hsplit : ∀ f : Fin 24 → ZMod 2,
      ∑ i : Fin 24, f i =
        (∑ i : Fin 12, f (Fin.castAdd 12 i)) + (∑ i : Fin 12, f (Fin.natAdd 12 i)) :=
    fun f => Fin.sum_univ_add (a := 12) (b := 12) f
  have hcast : ∀ (u : Fin 12 → ZMod 2) (i : Fin 12),
      golayEncode u (Fin.castAdd 12 i) = u i := by
    intro u i
    simp [golayEncode, Fin.castAdd, i.isLt]
  have hnat : ∀ (u : Fin 12 → ZMod 2) (i : Fin 12),
      golayEncode u (Fin.natAdd 12 i) = ∑ k : Fin 12, u k * golayB k i := by
    intro u i
    have hnot : ¬ (12 + i.val < 12) := by omega
    simp [golayEncode]
  have hadd : ∀ a b : ZMod 2, a + b = 0 → a = b := by decide
  have hself : ∀ a : ZMod 2, a + a = 0 := by decide
  constructor
  · intro hw
    let u : Fin 12 → ZMod 2 := fun i => w (Fin.castAdd 12 i)
    have hu : ∀ i : Fin 12, u i = ∑ j : Fin 12, w (Fin.natAdd 12 j) * golayB i j := by
      intro i
      have h0 := hw (golayEncode (fun k => if k = i then 1 else 0)) ⟨_, rfl⟩
      rw [hsplit] at h0
      simp only [hcast, hnat] at h0
      have h1 : (∑ j : Fin 12, w (Fin.castAdd 12 j) * (if j = i then 1 else 0)) = u i := by
        simp [u]
      have h2 : (∑ j : Fin 12, w (Fin.natAdd 12 j) *
          ∑ k : Fin 12, (if k = i then 1 else 0) * golayB k j) =
          ∑ j : Fin 12, w (Fin.natAdd 12 j) * golayB i j := by
        refine Finset.sum_congr rfl fun j _ => ?_
        simp
      rw [h1, h2] at h0
      exact hadd _ _ h0
    refine ⟨u, ?_⟩
    ext j
    by_cases hj : j.val < 12
    · have hjeq : Fin.castAdd 12 ⟨j.val, hj⟩ = j := by
        ext
        simp [Fin.castAdd]
      simp only [golayEncode, LinearMap.coe_mk, AddHom.coe_mk, hj, ↓reduceDIte, u, hjeq]
    · set k : Fin 12 := ⟨j.val - 12, by omega⟩
      have hjeq : Fin.natAdd 12 k = j := by
        ext
        simp [k]
        omega
      rw [← hjeq, hnat]
      calc
        ∑ i : Fin 12, u i * golayB i k
            = ∑ i : Fin 12, (∑ l : Fin 12, w (Fin.natAdd 12 l) * golayB i l) * golayB i k := by
              simp only [hu]
        _ = ∑ i : Fin 12, ∑ l : Fin 12, w (Fin.natAdd 12 l) * (golayB i l * golayB i k) := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun l _ => ?_
              ring
        _ = ∑ l : Fin 12, ∑ i : Fin 12, w (Fin.natAdd 12 l) * (golayB i l * golayB i k) :=
              Finset.sum_comm
        _ = ∑ l : Fin 12, w (Fin.natAdd 12 l) * ∑ i : Fin 12, golayB i l * golayB i k := by
              refine Finset.sum_congr rfl fun l _ => ?_
              rw [← Finset.mul_sum]
        _ = ∑ l : Fin 12, w (Fin.natAdd 12 l) * (if l = k then 1 else 0) := by
              simp only [golayB_transpose_mul]
        _ = w (Fin.natAdd 12 k) := by
              simp
  · rintro ⟨u, rfl⟩ c ⟨v, rfl⟩
    rw [hsplit]
    simp only [hcast, hnat]
    have h2 : ∑ k : Fin 12, (∑ i : Fin 12, u i * golayB i k) * (∑ j : Fin 12, v j * golayB j k) =
        ∑ i : Fin 12, u i * v i := by
      calc
        ∑ k : Fin 12, (∑ i : Fin 12, u i * golayB i k) * (∑ j : Fin 12, v j * golayB j k)
            = ∑ k : Fin 12, ∑ i : Fin 12, ∑ j : Fin 12,
                (u i * v j) * (golayB i k * golayB j k) := by
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ => ?_
              ring
        _ = ∑ i : Fin 12, ∑ j : Fin 12, ∑ k : Fin 12,
              (u i * v j) * (golayB i k * golayB j k) := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.sum_comm]
        _ = ∑ i : Fin 12, ∑ j : Fin 12,
              (u i * v j) * ∑ k : Fin 12, golayB i k * golayB j k := by
              refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
              rw [← Finset.mul_sum]
        _ = ∑ i : Fin 12, ∑ j : Fin 12, (u i * v j) * (if i = j then 1 else 0) := by
              simp only [golayB_mul_transpose]
        _ = ∑ i : Fin 12, u i * v i := by
              simp
    rw [h2]
    exact hself _


private def fin24Equiv : Fin 12 ⊕ Fin 12 ≃ Fin 24 where
  toFun
    | Sum.inl i => ⟨i.val, by omega⟩
    | Sum.inr i => ⟨12 + i.val, by omega⟩
  invFun j :=
    if h : j.val < 12 then Sum.inl ⟨j.val, h⟩ else Sum.inr ⟨j.val - 12, by omega⟩
  left_inv x := by
    cases x with
    | inl i => simp [i.isLt]
    | inr i =>
      have h : ¬ (12 + i.val < 12) := by omega
      simp [h]
  right_inv j := by
    by_cases h : j.val < 12
    · simp [h]
    · simp only [h, ↓reduceDIte]
      ext
      dsimp
      omega

private lemma golayEncode_inl (u : Fin 12 → ZMod 2) (i : Fin 12) :
    golayEncode u (fin24Equiv (Sum.inl i)) = u i := by
  simp [golayEncode, fin24Equiv, i.isLt]

private lemma golayEncode_inr (u : Fin 12 → ZMod 2) (i : Fin 12) :
    golayEncode u (fin24Equiv (Sum.inr i)) = ∑ k : Fin 12, u k * golayB k i := by
  have hnot : ¬ (12 + i.val < 12) := by omega
  simp [golayEncode, fin24Equiv, hnot]

private def golayBBool (i j : Fin 12) : Bool :=
  if i.val = 0 then
    if j.val = 0 then false else true
  else if j.val = 0 then
    true
  else
    let m := ((j.val - 1) + 11 - (i.val - 1)) % 11
    m == 0 || m == 1 || m == 3 || m == 4 || m == 5 || m == 9

private lemma golayB_eq_ite (i j : Fin 12) :
    golayB i j = if golayBBool i j then 1 else 0 := by
  unfold golayB golayBBool
  split_ifs <;> simp_all

private lemma card_filter_fin12_eq_countP (p : Fin 12 → Bool) :
    (Finset.univ.filter fun k : Fin 12 => p k = true).card = (List.finRange 12).countP p := by
  rw [List.countP_eq_length_filter]
  rw [← List.toFinset_card_of_nodup ((List.nodup_finRange 12).filter p)]
  refine congrArg Finset.card ?_
  ext k
  simp

private lemma golayBBool_row_weight :
    ∀ a : Fin 12, 4 ≤ (List.finRange 12).countP (fun k => golayBBool a k) := by
  decide

private lemma golayBBool_col_weight :
    ∀ b : Fin 12, 4 ≤ (List.finRange 12).countP (fun k => golayBBool k b) := by
  decide

private lemma golayBBool_pair_weight :
    ∀ a b : Fin 12, a < b →
      3 ≤ (List.finRange 12).countP (fun k => xor (golayBBool a k) (golayBBool b k)) := by
  decide

/-- The extended binary Golay code `𝒢₂₄` has minimum Hamming weight at least 8. -/
theorem golayCode_minWeight (c : Fin 24 → ZMod 2) (hc : c ∈ golayCode) (hne : c ≠ 0) :
    8 ≤ hammingWeight c := by
  obtain ⟨u, rfl⟩ := hc
  let v : Fin 12 → ZMod 2 := fun j => ∑ i : Fin 12, u i * golayB i j
  have hwt : hammingWeight (golayEncode u) = hammingWeight u + hammingWeight v := by
    simp only [hammingWeight, Finset.card_filter]
    rw [← Equiv.sum_comp fin24Equiv]
    rw [Fintype.sum_sum_type]
    refine congrArg₂ (· + ·) ?_ ?_
    · refine Finset.sum_congr rfl fun i _ => ?_
      have h := golayEncode_inl u i
      split_ifs <;> simp_all
    · refine Finset.sum_congr rfl fun i _ => ?_
      have h : golayEncode u (fin24Equiv (Sum.inr i)) = v i := golayEncode_inr u i
      split_ifs <;> simp_all
  have hu_from_v : ∀ j : Fin 12, u j = ∑ k : Fin 12, v k * golayB j k := by
    intro j
    calc
      u j = ∑ i : Fin 12, u i * (if i = j then (1 : ZMod 2) else 0) := by
            simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      _ = ∑ i : Fin 12, u i * (∑ k : Fin 12, golayB i k * golayB j k) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [golayB_mul_transpose]
      _ = ∑ i : Fin 12, ∑ k : Fin 12, u i * golayB i k * golayB j k := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ => ?_
            ring
      _ = ∑ k : Fin 12, ∑ i : Fin 12, u i * golayB i k * golayB j k := Finset.sum_comm
      _ = ∑ k : Fin 12, v k * golayB j k := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [← Finset.sum_mul]
  have hu_ne : u ≠ 0 := by
    rintro rfl
    exact hne (map_zero golayEncode)
  have hv_ne : v ≠ 0 := by
    intro hv0
    apply hu_ne
    ext j
    rw [hu_from_v j]
    simp [hv0]
  have hpos_of_ne : ∀ w : Fin 12 → ZMod 2, w ≠ 0 → 0 < hammingWeight w := by
    intro w hw
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hw
    exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  have hpos_u : 0 < hammingWeight u := hpos_of_ne u hu_ne
  have hpos_v : 0 < hammingWeight v := hpos_of_ne v hv_ne
  have hdiv : 4 ∣ hammingWeight (golayEncode u) := golayCode_doublyEven _ ⟨u, rfl⟩
  by_contra hlt
  push Not at hlt
  obtain ⟨m, hm⟩ := hdiv
  have hsum : hammingWeight u + hammingWeight v = 4 := by omega
  have hcases : hammingWeight u = 1 ∨ hammingWeight v = 1 ∨ hammingWeight u = 2 := by omega
  have hsupp_sum : ∀ (w : Fin 12 → ZMod 2) (f : Fin 12 → ZMod 2),
      ∑ i : Fin 12, w i * f i = ∑ i ∈ Finset.univ.filter (fun i => w i ≠ 0), f i := by
    intro w f
    rw [← Finset.sum_subset (Finset.subset_univ _)]
    · refine Finset.sum_congr rfl fun i hi => ?_
      have hne0 : w i ≠ 0 := (Finset.mem_filter.mp hi).2
      rcases (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) (w i) with h | h
      · exact absurd h hne0
      · rw [h, one_mul]
    · intro i _ hi
      have hw0 : w i = 0 := by
        by_contra h
        exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      rw [hw0, zero_mul]
  rcases hcases with hu1 | hv1 | hu2
  · obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hu1
    have hv_eq : ∀ k, v k = golayB a k := by
      intro k
      change ∑ i : Fin 12, u i * golayB i k = golayB a k
      rw [hsupp_sum, ha, Finset.sum_singleton]
    have hcard : hammingWeight v = (List.finRange 12).countP (fun k => golayBBool a k) := by
      rw [← card_filter_fin12_eq_countP]
      unfold hammingWeight
      refine congrArg Finset.card ?_
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hv_eq, golayB_eq_ite]
      cases golayBBool a k <;> decide
    have := golayBBool_row_weight a
    omega
  · obtain ⟨b, hb⟩ := Finset.card_eq_one.mp hv1
    have hu_eq : ∀ j, u j = golayB j b := by
      intro j
      rw [hu_from_v j, hsupp_sum, hb, Finset.sum_singleton]
    have hcard : hammingWeight u = (List.finRange 12).countP (fun j => golayBBool j b) := by
      rw [← card_filter_fin12_eq_countP]
      unfold hammingWeight
      refine congrArg Finset.card ?_
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hu_eq, golayB_eq_ite]
      cases golayBBool j b <;> decide
    have := golayBBool_col_weight b
    omega
  · obtain ⟨a, b, hab, hS⟩ := Finset.card_eq_two.mp hu2
    have hpair : ∀ x y : Fin 12, x < y →
        (Finset.univ.filter fun i : Fin 12 => u i ≠ 0) = {x, y} → False := by
      intro x y hxy hS'
      have hv_eq : ∀ k, v k = golayB x k + golayB y k := by
        intro k
        change ∑ i : Fin 12, u i * golayB i k = golayB x k + golayB y k
        rw [hsupp_sum, hS', Finset.sum_pair hxy.ne]
      have hcard : hammingWeight v =
          (List.finRange 12).countP (fun k => xor (golayBBool x k) (golayBBool y k)) := by
        rw [← card_filter_fin12_eq_countP]
        unfold hammingWeight
        refine congrArg Finset.card ?_
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hv_eq, golayB_eq_ite]
        cases golayBBool x k <;> cases golayBBool y k <;> decide
      have := golayBBool_pair_weight x y hxy
      omega
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · exact hpair a b hlt hS
    · exact hpair b a hgt (by rw [hS, Finset.pair_comm])

/-! ### Section 3: Explicit Rank-24 Even Unimodular Lattices (`Λ₂₄` and `D₂₄⁺`) -/

/-- The Leech lattice `Λ₂₄ ⊆ ℝ²⁴`, constructed from the extended binary Golay code `𝒢₂₄`
via the standard `1/√8` Construction-A twist: `v = x / √8` where `x ∈ ℤ²⁴`, `xᵢ ≡ m (mod 2)`,
`((x - m·1) / 2) mod 2 ∈ 𝒢₂₄`, and `∑ xᵢ ≡ 4 m (mod 8)` for some `m ∈ ℤ`. -/
def leechLattice : Submodule ℤ (EuclideanSpace ℝ (Fin 24)) where
  carrier := {v | ∃ (x : Fin 24 → ℤ) (m : ℤ),
    (∀ i, (x i - m) % 2 = 0) ∧
    (fun i => (((x i - m) / 2 : ℤ) : ZMod 2)) ∈ golayCode ∧
    (∑ i : Fin 24, x i - 4 * m) % 8 = 0 ∧
    ∀ i, v i = (x i : ℝ) / Real.sqrt 8}
  zero_mem' := by
    refine ⟨0, 0, fun _ => by simp, ?_, by simp, fun _ => by simp⟩
    have h0 : (fun _ : Fin 24 => (((0 - 0 : ℤ) / 2 : ℤ) : ZMod 2)) = 0 := by ext i; simp
    simpa [Pi.zero_apply] using (h0 ▸ golayCode.zero_mem)
  add_mem' := by
    rintro u v ⟨x, m₁, hm₁, hc₁, hs₁, hxu⟩ ⟨y, m₂, hm₂, hc₂, hs₂, hyv⟩
    refine ⟨x + y, m₁ + m₂, ?_, ?_, ?_, fun i => by simp [hxu i, hyv i, add_div]⟩
    · intro i
      have h1 := hm₁ i
      have h2 := hm₂ i
      simp only [Pi.add_apply]
      omega
    · have hfun :
          (fun i => ((((x + y) i - (m₁ + m₂)) / 2 : ℤ) : ZMod 2)) =
          (fun i => (((x i - m₁) / 2 : ℤ) : ZMod 2)) +
          (fun i => (((y i - m₂) / 2 : ℤ) : ZMod 2)) := by
        ext i
        have h1 := hm₁ i
        have h2 := hm₂ i
        have hdiv : ((x + y) i - (m₁ + m₂)) / 2 = (x i - m₁) / 2 + (y i - m₂) / 2 := by
          simp only [Pi.add_apply]
          omega
        change ((((x + y) i - (m₁ + m₂)) / 2 : ℤ) : ZMod 2) =
          (((x i - m₁) / 2 : ℤ) : ZMod 2) + (((y i - m₂) / 2 : ℤ) : ZMod 2)
        rw [hdiv, Int.cast_add]
      rw [hfun]
      exact golayCode.add_mem hc₁ hc₂
    · have hsum :
          ∑ i : Fin 24, (x + y) i - 4 * (m₁ + m₂) =
          (∑ i : Fin 24, x i - 4 * m₁) + (∑ i : Fin 24, y i - 4 * m₂) := by
        simp [Finset.sum_add_distrib]
        ring
      rw [hsum]
      omega
  smul_mem' := by
    rintro a v ⟨x, m, hm, hc, hs, hxv⟩
    refine ⟨a • x, a * m, ?_, ?_, ?_, fun i => by simp [hxv i, mul_div_assoc]⟩
    · intro i
      obtain ⟨k, hk⟩ : 2 ∣ (x i - m) := Int.dvd_of_emod_eq_zero (hm i)
      have hfac : (a • x) i - a * m = 2 * (a * k) := by
        simp only [Pi.smul_apply, smul_eq_mul]
        calc a * x i - a * m = a * (x i - m) := by ring
          _ = a * (2 * k) := by rw [hk]
          _ = 2 * (a * k) := by ring
      rw [hfac]
      exact Int.mul_emod_right 2 (a * k)
    · have hfun :
          (fun i => ((((a • x) i - a * m) / 2 : ℤ) : ZMod 2)) =
          (a : ZMod 2) • (fun i => (((x i - m) / 2 : ℤ) : ZMod 2)) := by
        ext i
        obtain ⟨k, hk⟩ : 2 ∣ (x i - m) := Int.dvd_of_emod_eq_zero (hm i)
        have hdiv1 : (x i - m) / 2 = k := by omega
        have hfac : (a • x) i - a * m = 2 * (a * k) := by
          simp only [Pi.smul_apply, smul_eq_mul]
          calc a * x i - a * m = a * (x i - m) := by ring
            _ = a * (2 * k) := by rw [hk]
            _ = 2 * (a * k) := by ring
        have hdiv2 : ((a • x) i - a * m) / 2 = a * k := by omega
        change ((((a • x) i - a * m) / 2 : ℤ) : ZMod 2) =
          (a : ZMod 2) * (((x i - m) / 2 : ℤ) : ZMod 2)
        rw [hdiv1, hdiv2, Int.cast_mul]
      rw [hfun]
      exact golayCode.smul_mem (a : ZMod 2) hc
    · obtain ⟨q, hq⟩ : 8 ∣ (∑ i : Fin 24, x i - 4 * m) := Int.dvd_of_emod_eq_zero hs
      have hsum : ∑ i : Fin 24, (a • x) i - 4 * (a * m) = 8 * (a * q) := by
        have hmul : ∑ i : Fin 24, (a • x) i = a * ∑ i : Fin 24, x i := by
          simp [Finset.mul_sum]
        calc ∑ i : Fin 24, (a • x) i - 4 * (a * m)
            = a * (∑ i : Fin 24, x i - 4 * m) := by rw [hmul]; ring
          _ = a * (8 * q) := by rw [hq]
          _ = 8 * (a * q) := by ring
      rw [hsum]
      exact Int.mul_emod_right 8 (a * q)

/-- The Leech lattice `Λ₂₄` is an even lattice: every vector has even integer squared norm. -/
theorem leechLattice_isEven : IsEvenLattice leechLattice := by
  intro v hv
  rcases hv with ⟨x, m, hm, hc, hs, hxv⟩
  let y : Fin 24 → ℤ := fun i => (x i - m) / 2
  let c : Fin 24 → ZMod 2 := fun i => (y i : ZMod 2)
  let b : Fin 24 → ℤ := fun i => y i % 2
  let z : Fin 24 → ℤ := fun i => y i / 2
  have hxi : ∀ i, x i = m + 2 * b i + 4 * z i := by
    intro i
    have hmi := hm i
    dsimp only [y, b, z]
    omega
  have hb01 : ∀ i, b i = 0 ∨ b i = 1 := by
    intro i
    dsimp only [b]
    omega
  have hbc : ∀ i, b i = if c i ≠ 0 then 1 else 0 := by
    intro i
    have hy : y i = b i + 2 * z i := by dsimp only [b, z]; omega
    have hci : c i = (b i : ZMod 2) := by
      dsimp only [c]
      rw [hy, Int.cast_add, Int.cast_mul]
      have h2 : ((2 : ℤ) : ZMod 2) = 0 := by decide
      rw [h2, zero_mul, add_zero]
    rcases hb01 i with h0 | h1
    · simp [hci, h0]
    · simp [hci, h1]
  have hB_eq : ∑ i : Fin 24, b i = (hammingWeight c : ℤ) := by
    calc ∑ i : Fin 24, b i
        = ∑ i : Fin 24, (if c i ≠ 0 then (1 : ℤ) else 0) :=
          Finset.sum_congr rfl fun i _ => hbc i
      _ = ((Finset.univ.filter fun i => c i ≠ 0).card : ℤ) := by
          rw [Finset.sum_boole]
      _ = (hammingWeight c : ℤ) := rfl
  obtain ⟨k, hk⟩ : 4 ∣ hammingWeight c := golayCode_doublyEven c hc
  have hB : ∑ i : Fin 24, b i = 4 * (k : ℤ) := by
    rw [hB_eq, hk]
    push_cast
    ring
  have hsum_x : ∑ i : Fin 24, x i =
      24 * m + 2 * ∑ i : Fin 24, b i + 4 * ∑ i : Fin 24, z i := by
    calc ∑ i : Fin 24, x i
        = ∑ i : Fin 24, (m + 2 * b i + 4 * z i) :=
          Finset.sum_congr rfl fun i _ => hxi i
      _ = ∑ _i : Fin 24, m + ∑ i : Fin 24, 2 * b i + ∑ i : Fin 24, 4 * z i := by
          simp [Finset.sum_add_distrib]
      _ = 24 * m + 2 * ∑ i : Fin 24, b i + 4 * ∑ i : Fin 24, z i := by
          simp [Finset.mul_sum]
  have hmz_mod : (m + ∑ i : Fin 24, z i) % 2 = 0 := by
    omega
  obtain ⟨t, ht⟩ : 2 ∣ (m + ∑ i : Fin 24, z i) := Int.dvd_of_emod_eq_zero hmz_mod
  have hsq_i : ∀ i, x i ^ 2 =
      m ^ 2 + 4 * (1 + m) * b i + 8 * m * z i + 16 * (z i ^ 2 + b i * z i) := by
    intro i
    have hbi_sq : b i ^ 2 = b i := by
      rcases hb01 i with h0 | h1
      · simp [h0]
      · simp [h1]
    rw [hxi i]
    linear_combination 4 * hbi_sq
  let q : ℤ := m ^ 2 + m * t + (1 + m) * (k : ℤ) + ∑ i : Fin 24, (z i ^ 2 + b i * z i)
  have hsum_sq : ∑ i : Fin 24, x i ^ 2 = 16 * q := by
    have h1 : ∑ i : Fin 24, x i ^ 2 =
        24 * m ^ 2 + 4 * (1 + m) * ∑ i : Fin 24, b i +
        8 * m * ∑ i : Fin 24, z i + 16 * ∑ i : Fin 24, (z i ^ 2 + b i * z i) := by
      calc ∑ i : Fin 24, x i ^ 2
          = ∑ i : Fin 24,
              (m ^ 2 + 4 * (1 + m) * b i + 8 * m * z i + 16 * (z i ^ 2 + b i * z i)) :=
            Finset.sum_congr rfl fun i _ => hsq_i i
        _ = ∑ _i : Fin 24, m ^ 2 + ∑ i : Fin 24, 4 * (1 + m) * b i +
            ∑ i : Fin 24, 8 * m * z i + ∑ i : Fin 24, 16 * (z i ^ 2 + b i * z i) := by
            simp [Finset.sum_add_distrib]
        _ = 24 * m ^ 2 + 4 * (1 + m) * ∑ i : Fin 24, b i +
            8 * m * ∑ i : Fin 24, z i + 16 * ∑ i : Fin 24, (z i ^ 2 + b i * z i) := by
            simp [Finset.mul_sum]
    have hZ : ∑ i : Fin 24, z i = 2 * t - m := by linarith
    rw [h1, hB, hZ]
    dsimp only [q]
    ring
  have hinner : ⟪v, v⟫ = (∑ i : Fin 24, (x i : ℝ) ^ 2) / 8 := by
    rw [PiLp.inner_apply]
    have hsq8 : Real.sqrt 8 ^ 2 = 8 := Real.sq_sqrt (by norm_num)
    calc ∑ i : Fin 24, ⟪v i, v i⟫
        = ∑ i : Fin 24, (x i : ℝ) ^ 2 / 8 := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [RCLike.inner_apply, starRingEnd_apply, star_trivial, hxv i, ← sq, div_pow, hsq8]
      _ = (∑ i : Fin 24, (x i : ℝ) ^ 2) / 8 := by rw [Finset.sum_div]
  refine ⟨q, ?_⟩
  rw [hinner]
  have hcast : (∑ i : Fin 24, (x i : ℝ) ^ 2) = 16 * (q : ℝ) := by
    have h1 : ((∑ i : Fin 24, x i ^ 2 : ℤ) : ℝ) = ((16 * q : ℤ) : ℝ) := by rw [hsum_sq]
    push_cast at h1
    exact h1
  rw [hcast]
  ring

/-- Every vector in the dual of `Λ₂₄` lies in `Λ₂₄`. -/
theorem leechLattice_dual_le : dualLattice leechLattice ≤ leechLattice := by
  intro w hw
  let u : Fin 24 → ℝ := fun i => Real.sqrt 8 * w i
  have h8ne : Real.sqrt 8 ≠ 0 := by positivity
  have h8sq : Real.sqrt 8 ^ 2 = 8 := Real.sq_sqrt (by norm_num)
  have hpair : ∀ (y : Fin 24 → ℤ) (my : ℤ),
      (∀ i, (y i - my) % 2 = 0) →
      (fun i => (((y i - my) / 2 : ℤ) : ZMod 2)) ∈ golayCode →
      (∑ i : Fin 24, y i - 4 * my) % 8 = 0 →
      ∃ k : ℤ, ∑ i : Fin 24, (y i : ℝ) * u i = 8 * (k : ℝ) := by
    intro y my hmy hcg hsum
    let v : EuclideanSpace ℝ (Fin 24) := WithLp.toLp 2 (fun i => (y i : ℝ) / Real.sqrt 8)
    have hv : v ∈ leechLattice := ⟨y, my, hmy, hcg, hsum, fun _ => rfl⟩
    obtain ⟨k, hk⟩ := hw v hv
    refine ⟨k, ?_⟩
    have hinner : ⟪v, w⟫ = (∑ i : Fin 24, (y i : ℝ) * u i) / 8 := by
      rw [PiLp.inner_apply, Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [RCLike.inner_apply, conj_trivial, u, v]
      field_simp [h8ne]
      rw [h8sq]
    rw [hinner] at hk
    linarith
  have hx_ex : ∀ i : Fin 24, ∃ k : ℤ, u i = (k : ℝ) := by
    intro i
    let y : Fin 24 → ℤ := fun j => if j = i then 8 else 0
    obtain ⟨k, hk⟩ := hpair y 0
      (fun j => by dsimp [y]; split_ifs <;> omega)
      (by
        have h0 : (fun j : Fin 24 => (((y j - 0) / 2 : ℤ) : ZMod 2)) = 0 := by
          ext j
          dsimp [y]
          split_ifs <;> decide
        rw [h0]
        exact golayCode.zero_mem)
      (by
        have hs : ∑ j : Fin 24, y j = 8 := by simp [y]
        rw [hs]
        norm_num)
    have hsum : ∑ j : Fin 24, (y j : ℝ) * u j = 8 * u i := by
      simp [y]
    rw [hsum] at hk
    exact ⟨k, by linarith⟩
  choose x hx using hx_ex
  have hxw : ∀ i : Fin 24, w i = (x i : ℝ) / Real.sqrt 8 := by
    intro i
    have h1 : Real.sqrt 8 * w i = (x i : ℝ) := hx i
    rw [← h1]
    field_simp [h8ne]
  have hpair_int : ∀ (y : Fin 24 → ℤ) (my : ℤ),
      (∀ i, (y i - my) % 2 = 0) →
      (fun i => (((y i - my) / 2 : ℤ) : ZMod 2)) ∈ golayCode →
      (∑ i : Fin 24, y i - 4 * my) % 8 = 0 →
      8 ∣ ∑ i : Fin 24, y i * x i := by
    intro y my hmy hcg hsum
    obtain ⟨k, hk⟩ := hpair y my hmy hcg hsum
    refine ⟨k, ?_⟩
    have hcast : ((∑ i : Fin 24, y i * x i : ℤ) : ℝ) = ((8 * k : ℤ) : ℝ) := by
      push_cast
      simpa [hx] using hk
    exact_mod_cast hcast
  let m : ℤ := x 0
  have hm : ∀ i : Fin 24, (x i - m) % 2 = 0 := by
    intro i
    let y : Fin 24 → ℤ := fun j => (if j = i then 4 else 0) + (if j = 0 then 4 else 0)
    have hdvd : 8 ∣ ∑ j : Fin 24, y j * x j := hpair_int y 0
      (fun j => by dsimp [y]; split_ifs <;> omega)
      (by
        have h0 : (fun j : Fin 24 => (((y j - 0) / 2 : ℤ) : ZMod 2)) = 0 := by
          ext j
          dsimp [y]
          split_ifs <;> decide
        rw [h0]
        exact golayCode.zero_mem)
      (by
        have hs : ∑ j : Fin 24, y j = 8 := by
          simp [y, Finset.sum_add_distrib]
        rw [hs]
        norm_num)
    have hsum : ∑ j : Fin 24, y j * x j = 4 * x i + 4 * x 0 := by
      simp [y, add_mul, Finset.sum_add_distrib]
    rw [hsum] at hdvd
    obtain ⟨q, hq⟩ := hdvd
    dsimp [m]
    omega
  have hc : (fun i => (((x i - m) / 2 : ℤ) : ZMod 2)) ∈ golayCode := by
    rw [← golayCode_selfDual]
    intro c hc_mem
    let b : Fin 24 → ℤ := fun i => ((c i).val : ℤ)
    have hb_sum : ∑ i : Fin 24, b i = (hammingWeight c : ℤ) := by
      unfold hammingWeight
      rw [Finset.card_eq_sum_ones, Finset.sum_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp [b]
      generalize c i = z
      fin_cases z <;> decide
    have h4_dvd : (4 : ℤ) ∣ ∑ i : Fin 24, b i := by
      rw [hb_sum]
      exact_mod_cast golayCode_doublyEven c hc_mem
    let y : Fin 24 → ℤ := fun i => 2 * b i
    have hdvd : 8 ∣ ∑ i : Fin 24, y i * x i := hpair_int y 0
      (fun i => by dsimp [y]; omega)
      (by
        have hfun : (fun i : Fin 24 => (((y i - 0) / 2 : ℤ) : ZMod 2)) = c := by
          ext i
          dsimp [y, b]
          have hdiv : (2 * ((c i).val : ℤ) - 0) / 2 = ((c i).val : ℤ) := by omega
          rw [hdiv]
          simp
        rw [hfun]
        exact hc_mem)
      (by
        obtain ⟨q, hq⟩ := h4_dvd
        have hs : ∑ i : Fin 24, y i - 4 * 0 = 8 * q := by
          have : ∑ i : Fin 24, y i = 2 * ∑ i : Fin 24, b i := by
            simp [y, Finset.mul_sum]
          rw [this, hq]
          ring
        rw [hs]
        exact Int.mul_emod_right 8 q)
    have hdecomp : ∑ i : Fin 24, y i * x i =
        4 * ∑ i : Fin 24, ((x i - m) / 2) * b i + 2 * m * ∑ i : Fin 24, b i := by
      have h1 : ∀ i : Fin 24, y i * x i = 4 * (((x i - m) / 2) * b i) + 2 * m * b i := by
        intro i
        have hmi := hm i
        have hxi : x i = 2 * ((x i - m) / 2) + m := by omega
        calc y i * x i = 2 * b i * x i := rfl
          _ = 2 * b i * (2 * ((x i - m) / 2) + m) := congrArg (2 * b i * ·) hxi
          _ = 4 * (((x i - m) / 2) * b i) + 2 * m * b i := by ring
      simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum]
    have h2_dvd : (2 : ℤ) ∣ ∑ i : Fin 24, ((x i - m) / 2) * b i := by
      obtain ⟨q1, hq1⟩ := hdvd
      obtain ⟨q2, hq2⟩ := h4_dvd
      rw [hq1, hq2] at hdecomp
      refine ⟨q1 - m * q2, ?_⟩
      linarith
    have hcast :
        ∑ i : Fin 24, (((x i - m) / 2 : ℤ) : ZMod 2) * c i =
        ((∑ i : Fin 24, ((x i - m) / 2) * b i : ℤ) : ZMod 2) := by
      push_cast
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp [b]
      simp
    rw [hcast]
    obtain ⟨q, hq⟩ := h2_dvd
    rw [hq, Int.cast_mul]
    have h2z : ((2 : ℤ) : ZMod 2) = 0 := rfl
    rw [h2z, zero_mul]
  have hs : (∑ i : Fin 24, x i - 4 * m) % 8 = 0 := by
    let y : Fin 24 → ℤ := fun i => if i = 0 then -3 else 1
    have hdvd : 8 ∣ ∑ i : Fin 24, y i * x i := hpair_int y 1
      (fun i => by dsimp [y]; split_ifs <;> omega)
      (by
        have h0 : (fun i : Fin 24 => (((y i - 1) / 2 : ℤ) : ZMod 2)) = 0 := by
          ext i
          dsimp [y]
          split_ifs <;> decide
        rw [h0]
        exact golayCode.zero_mem)
      (by
        have hsum_y : ∑ i : Fin 24, y i = 20 := by
          have : ∑ i : Fin 24, y i = ∑ i : Fin 24, ((1 : ℤ) - if i = 0 then 4 else 0) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            dsimp [y]
            split_ifs <;> ring
          rw [this, Finset.sum_sub_distrib]
          simp
        rw [hsum_y]
        norm_num)
    have hsum_yx : ∑ i : Fin 24, y i * x i = ∑ i : Fin 24, x i - 4 * m := by
      have : ∑ i : Fin 24, y i * x i =
          ∑ i : Fin 24, (x i - (if i = 0 then 4 else 0) * x i) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        dsimp [y]
        split_ifs <;> ring
      rw [this, Finset.sum_sub_distrib]
      simp [m]
    rw [hsum_yx] at hdvd
    exact Int.emod_eq_zero_of_dvd hdvd
  exact ⟨x, m, hm, hc, hs, hxw⟩

/-- The Leech lattice `Λ₂₄` is an even unimodular lattice in `ℝ²⁴`. -/
theorem leechLattice_isEvenUnimodular : IsEvenUnimodular leechLattice := by
  refine ⟨leechLattice_isEven, ?_⟩
  have hle : leechLattice ≤ dualLattice leechLattice :=
    (le_dualLattice_iff_isIntegral leechLattice).2
      (isIntegralLattice_of_isEven leechLattice_isEven)
  have heq : dualLattice leechLattice = leechLattice :=
    le_antisymm leechLattice_dual_le hle
  simp [heq]

/-- The Leech lattice `Λ₂₄` has no roots (no vectors of squared norm 2). -/
theorem leechLattice_rootSet_empty : rootSet leechLattice = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  intro v hv
  rcases hv with ⟨⟨x, m, hm, hc, hs, hxv⟩, hnorm⟩
  have hv_sq : ∑ i : Fin 24, (v i) ^ 2 = 2 := by
    rw [PiLp.inner_apply] at hnorm
    simpa [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs] using hnorm
  have hsum_sq_real : (∑ i : Fin 24, (x i : ℝ) ^ 2) = 16 := by
    have h8 : (Real.sqrt 8) ^ 2 = 8 := Real.sq_sqrt (by norm_num)
    have h1 : ∑ i : Fin 24, (x i : ℝ) ^ 2 / 8 = 2 := by
      simpa [hxv, div_pow, h8] using hv_sq
    rw [← Finset.sum_div] at h1
    linarith
  have hsum_sq : ∑ i : Fin 24, x i ^ 2 = 16 := by
    exact_mod_cast hsum_sq_real
  by_cases hm_even : m % 2 = 0
  · let y : Fin 24 → ℤ := fun i => x i / 2
    have hxy : ∀ i, x i = 2 * y i := by
      intro i
      have hmi := hm i
      dsimp [y]
      omega
    have hy_sq : ∑ i : Fin 24, y i ^ 2 = 4 := by
      have h4 : ∑ i : Fin 24, x i ^ 2 = 4 * ∑ i : Fin 24, y i ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hxy i]
        ring
      omega
    have hy_sum : (∑ i : Fin 24, y i) % 4 = 0 := by
      have h2 : ∑ i : Fin 24, x i = 2 * ∑ i : Fin 24, y i := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => hxy i
      omega
    let w : Fin 24 → ZMod 2 := fun i => (y i : ZMod 2)
    have hw : w ∈ golayCode := by
      have hwc : w = (fun i => (((x i - m) / 2 : ℤ) : ZMod 2)) +
          (((m / 2 : ℤ) : ZMod 2)) • (fun _ : Fin 24 => (1 : ZMod 2)) := by
        ext i
        have hmi := hm i
        have hdiv : (x i - m) / 2 + m / 2 = y i := by
          dsimp [y]
          omega
        simp only [w, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_one]
        rw [← Int.cast_add, hdiv]
      rw [hwc]
      exact golayCode.add_mem hc (golayCode.smul_mem _ allOnes_mem_golayCode)
    by_cases hw_ne : w ≠ 0
    · have h8 : 8 ≤ hammingWeight w := golayCode_minWeight w hw hw_ne
      have hle : (hammingWeight w : ℤ) ≤ ∑ i : Fin 24, y i ^ 2 := by
        unfold hammingWeight
        calc ((Finset.univ.filter fun i : Fin 24 => w i ≠ 0).card : ℤ)
            = ∑ _i ∈ Finset.univ.filter (fun i : Fin 24 => w i ≠ 0), (1 : ℤ) := by simp
          _ ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin 24 => w i ≠ 0), y i ^ 2 := by
              refine Finset.sum_le_sum fun i hi => ?_
              have hwi : w i ≠ 0 := (Finset.mem_filter.mp hi).2
              have hyi : y i ≠ 0 := fun h => hwi (by simp [w, h])
              rcases lt_or_gt_of_ne hyi with h | h <;> nlinarith
          _ ≤ ∑ i : Fin 24, y i ^ 2 := by
              refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) ?_
              intro i _ _
              exact sq_nonneg (y i)
      omega
    · push Not at hw_ne
      let z : Fin 24 → ℤ := fun i => y i / 2
      have hyz : ∀ i, y i = 2 * z i := by
        intro i
        have hwi : (y i : ZMod 2) = 0 := congr_fun hw_ne i
        have hdvd : (2 : ℤ) ∣ y i := (ZMod.intCast_zmod_eq_zero_iff_dvd (y i) 2).mp hwi
        dsimp [z]
        omega
      have hz_sq : ∑ i : Fin 24, z i ^ 2 = 1 := by
        have h4 : ∑ i : Fin 24, y i ^ 2 = 4 * ∑ i : Fin 24, z i ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [hyz i]
          ring
        omega
      have hz_sum : (∑ i : Fin 24, z i) % 2 = 0 := by
        have h2 : ∑ i : Fin 24, y i = 2 * ∑ i : Fin 24, z i := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => hyz i
        omega
      have h1 : ((∑ i : Fin 24, z i ^ 2 : ℤ) : ZMod 2) = 1 := by
        rw [hz_sq]
        norm_num
      have h2 : ((∑ i : Fin 24, z i : ℤ) : ZMod 2) = 0 := by
        rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
        omega
      have h3 : ((∑ i : Fin 24, z i ^ 2 : ℤ) : ZMod 2) = ((∑ i : Fin 24, z i : ℤ) : ZMod 2) := by
        push_cast
        refine Finset.sum_congr rfl fun i _ => ?_
        have hsq : ∀ a : ZMod 2, a ^ 2 = a := by decide
        exact hsq _
      rw [h1, h2] at h3
      exact one_ne_zero h3
  · have hge : ∀ i : Fin 24, (1 : ℤ) ≤ x i ^ 2 := by
      intro i
      have hmi := hm i
      have hne : x i ≠ 0 := by omega
      rcases lt_or_gt_of_ne hne with h | h <;> nlinarith
    have h24 : (24 : ℤ) ≤ ∑ i : Fin 24, x i ^ 2 := by
      calc (24 : ℤ) = ∑ _i : Fin 24, (1 : ℤ) := by simp
        _ ≤ ∑ i : Fin 24, x i ^ 2 := Finset.sum_le_sum fun i _ => hge i
    omega

/-- The Niemeier lattice `D₂₄⁺ ⊆ ℝ²⁴`, obtained by adjoining the spinor vector `(1/2, ..., 1/2)`
to the root lattice `D₂₄`: `v = x / 2` where `x ∈ ℤ²⁴` has uniform parity and `4 ∣ ∑ xᵢ`. -/
def d24PlusLattice : Submodule ℤ (EuclideanSpace ℝ (Fin 24)) where
  carrier := {v | ∃ (x : Fin 24 → ℤ) (m : ℤ),
    (∀ i, (x i - m) % 2 = 0) ∧
    (∑ i : Fin 24, x i) % 4 = 0 ∧
    ∀ i, v i = (x i : ℝ) / 2}
  zero_mem' := ⟨0, 0, fun _ => by simp, by simp, fun _ => by simp⟩
  add_mem' := by
    rintro u v ⟨x, m₁, hm₁, hs₁, hxu⟩ ⟨y, m₂, hm₂, hs₂, hyv⟩
    refine ⟨x + y, m₁ + m₂, ?_, ?_, fun i => by simp [hxu i, hyv i, add_div]⟩
    · intro i
      have h1 := hm₁ i
      have h2 := hm₂ i
      simp only [Pi.add_apply]
      omega
    · simp only [Pi.add_apply, Finset.sum_add_distrib]
      omega
  smul_mem' := by
    rintro a v ⟨x, m, hm, hs, hxv⟩
    refine ⟨a • x, a * m, ?_, ?_, fun i => by simp [hxv i, mul_div_assoc]⟩
    · intro i
      obtain ⟨k, hk⟩ : 2 ∣ (x i - m) := Int.dvd_of_emod_eq_zero (hm i)
      have hfac : (a • x) i - a * m = 2 * (a * k) := by
        simp only [Pi.smul_apply, smul_eq_mul]
        calc a * x i - a * m = a * (x i - m) := by ring
          _ = a * (2 * k) := by rw [hk]
          _ = 2 * (a * k) := by ring
      rw [hfac]
      exact Int.mul_emod_right 2 (a * k)
    · obtain ⟨q, hq⟩ : 4 ∣ ∑ i : Fin 24, x i := Int.dvd_of_emod_eq_zero hs
      have hsum : ∑ i : Fin 24, (a • x) i = 4 * (a * q) := by
        have hmul : ∑ i : Fin 24, (a • x) i = a * ∑ i : Fin 24, x i := by
          simp [Finset.mul_sum]
        calc ∑ i : Fin 24, (a • x) i = a * (∑ i : Fin 24, x i) := hmul
          _ = a * (4 * q) := by rw [hq]
          _ = 4 * (a * q) := by ring
      rw [hsum]
      exact Int.mul_emod_right 4 (a * q)

/-- The lattice `D₂₄⁺` is an even unimodular lattice in `ℝ²⁴`. -/
theorem d24PlusLattice_isEvenUnimodular : IsEvenUnimodular d24PlusLattice := by
  have heven : IsEvenLattice d24PlusLattice := by
    rintro v ⟨x, m, hm, hsum, hxv⟩
    have h8 : (8 : ℤ) ∣ ∑ i : Fin 24, x i ^ 2 := by
      by_cases hme : m % 2 = 0
      · have hdiff : (8 : ℤ) ∣ ∑ i : Fin 24, (x i ^ 2 - 2 * x i) := by
          refine Finset.dvd_sum fun i _ => ?_
          have hxi : x i % 2 = 0 := by
            have := hm i
            omega
          obtain ⟨k, hxk⟩ : ∃ k : ℤ, x i = 2 * k := ⟨x i / 2, by omega⟩
          rcases Int.even_or_odd k with ⟨q, rfl⟩ | ⟨q, rfl⟩
          · exact ⟨q * (2 * q - 1), by rw [hxk]; ring⟩
          · exact ⟨(2 * q + 1) * q, by rw [hxk]; ring⟩
        have h2sum : (8 : ℤ) ∣ 2 * ∑ i : Fin 24, x i := by
          obtain ⟨q, hq⟩ := Int.dvd_of_emod_eq_zero hsum
          exact ⟨q, by rw [hq]; ring⟩
        have hrew : ∑ i : Fin 24, x i ^ 2 =
            (∑ i : Fin 24, (x i ^ 2 - 2 * x i)) + 2 * ∑ i : Fin 24, x i := by
          rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
          ring
        rw [hrew]
        exact dvd_add hdiff h2sum
      · have hdiff : (8 : ℤ) ∣ ∑ i : Fin 24, (x i ^ 2 - 1) := by
          refine Finset.dvd_sum fun i _ => ?_
          have hxi : x i % 2 = 1 := by
            have := hm i
            omega
          obtain ⟨k, hxk⟩ : ∃ k : ℤ, x i = 2 * k + 1 := ⟨(x i - 1) / 2, by omega⟩
          rcases Int.even_or_odd k with ⟨q, rfl⟩ | ⟨q, rfl⟩
          · exact ⟨q * (2 * q + 1), by rw [hxk]; ring⟩
          · exact ⟨(2 * q + 1) * (q + 1), by rw [hxk]; ring⟩
        have hrew : ∑ i : Fin 24, x i ^ 2 = (∑ i : Fin 24, (x i ^ 2 - 1)) + 24 := by
          rw [Finset.sum_sub_distrib]
          simp
        rw [hrew]
        exact dvd_add hdiff ⟨3, by norm_num⟩
    obtain ⟨q, hq⟩ := h8
    refine ⟨q, ?_⟩
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    have hinner : ∑ i : Fin 24, v i * v i = ((∑ i : Fin 24, x i ^ 2 : ℤ) : ℝ) / 4 := by
      push_cast
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hxv i]
      ring
    rw [hinner, hq]
    push_cast
    ring
  refine ⟨heven, le_antisymm ?_
    ((le_dualLattice_iff_isIntegral d24PlusLattice).mpr (isIntegralLattice_of_isEven heven))⟩
  intro w hw
  have h2e : ∀ i : Fin 24, ∃ xi : ℤ, 2 * w i = (xi : ℝ) := by
    intro i
    let v : EuclideanSpace ℝ (Fin 24) :=
      WithLp.toLp 2 (fun k : Fin 24 => if k = i then (2 : ℝ) else 0)
    have hv : v ∈ d24PlusLattice := by
      refine ⟨fun k => if k = i then 4 else 0, 0, ?_, ?_, ?_⟩
      · intro k
        dsimp only
        split_ifs <;> norm_num
      · simp
      · intro k
        change (if k = i then (2 : ℝ) else 0) = ((if k = i then (4 : ℤ) else 0 : ℤ) : ℝ) / 2
        split_ifs <;> norm_num
    obtain ⟨k, hk⟩ := hw v hv
    refine ⟨k, ?_⟩
    have hkv : ⟪v, w⟫ = 2 * w i := by
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
      have : ∀ j : Fin 24, w j * v j = if j = i then 2 * w i else 0 := by
        intro j
        change w j * (if j = i then (2 : ℝ) else 0) = if j = i then 2 * w i else 0
        split_ifs with h
        · subst h; ring
        · ring
      simp [this]
    linarith
  choose x hx using h2e
  have hxw : ∀ i : Fin 24, w i = (x i : ℝ) / 2 := by
    intro i
    linarith [hx i]
  have hpar : ∀ i : Fin 24, (x i - x 0) % 2 = 0 := by
    intro i
    by_cases hi : i = 0
    · subst hi; simp
    · let v : EuclideanSpace ℝ (Fin 24) :=
        WithLp.toLp 2 (fun k : Fin 24 => if k = i ∨ k = 0 then (1 : ℝ) else 0)
      have hv : v ∈ d24PlusLattice := by
        refine ⟨fun k => if k = i ∨ k = 0 then 2 else 0, 0, ?_, ?_, ?_⟩
        · intro k
          dsimp only
          split_ifs <;> norm_num
        · have hsum2 : ∑ k : Fin 24, (if k = i ∨ k = 0 then (2 : ℤ) else 0) = 4 := by
            have hite : ∀ k : Fin 24,
                (if k = i ∨ k = 0 then (2 : ℤ) else 0) =
                (if k = i then 2 else 0) + (if k = 0 then 2 else 0) := by
              intro k
              by_cases hki : k = i
              · subst hki; simp [hi]
              · simp [hki]
            simp [hite, Finset.sum_add_distrib]
          rw [hsum2]
          norm_num
        · intro k
          change (if k = i ∨ k = 0 then (1 : ℝ) else 0) =
            ((if k = i ∨ k = 0 then (2 : ℤ) else 0 : ℤ) : ℝ) / 2
          split_ifs <;> norm_num
      obtain ⟨k, hk⟩ := hw v hv
      have hkv : ⟪v, w⟫ = w i + w 0 := by
        simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
        have hite : ∀ j : Fin 24,
            w j * v j = (if j = i then w i else 0) + (if j = 0 then w 0 else 0) := by
          intro j
          change w j * (if j = i ∨ j = 0 then (1 : ℝ) else 0) = _
          by_cases hji : j = i
          · subst hji; simp [hi]
          · by_cases hj0 : j = 0
            · subst hj0; simp [hji]
            · simp [hji, hj0]
        simp [hite, Finset.sum_add_distrib]
      have hadd : ((x i + x 0 : ℤ) : ℝ) = ((2 * k : ℤ) : ℝ) := by
        push_cast
        linarith [hx i, hx 0, hkv, hk]
      have haddZ : x i + x 0 = 2 * k := Int.cast_injective hadd
      omega
  have hsum4 : (∑ i : Fin 24, x i) % 4 = 0 := by
    let v : EuclideanSpace ℝ (Fin 24) := WithLp.toLp 2 (fun _ : Fin 24 => (1 : ℝ) / 2)
    have hv : v ∈ d24PlusLattice := by
      refine ⟨fun _ => 1, 1, fun _ => by norm_num, by norm_num, fun _ => ?_⟩
      change (1 : ℝ) / 2 = ((1 : ℤ) : ℝ) / 2
      norm_num
    obtain ⟨k, hk⟩ := hw v hv
    have hkv : ⟪v, w⟫ = ((∑ i : Fin 24, x i : ℤ) : ℝ) / 4 := by
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
      push_cast
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      change w i * ((1 : ℝ) / 2) = (x i : ℝ) / 4
      rw [hxw i]
      ring
    have hsumR : ((∑ i : Fin 24, x i : ℤ) : ℝ) = ((4 * k : ℤ) : ℝ) := by
      rw [Int.cast_mul, Int.cast_ofNat]
      linarith [hkv, hk]
    have hsumZ : ∑ i : Fin 24, x i = 4 * k := Int.cast_injective hsumR
    omega
  exact ⟨x, x 0, hpar, hsum4, hxw⟩


private lemma mem_rootSystemD_iff {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    v ∈ rootSystemD n ↔
      ∃ (i j : Fin n) (_ : i < j) (s₁ s₂ : Bool),
        (if s₁ then (1 : ℝ) else -1) • EuclideanSpace.single i 1 +
          (if s₂ then (1 : ℝ) else -1) • EuclideanSpace.single j 1 = v := by
  rw [rootSystemD, Finset.mem_image]
  constructor
  · rintro ⟨⟨⟨i, j⟩, ⟨s₁, s₂⟩⟩, hmem, hveq⟩
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and, and_true] at hmem
    exact ⟨i, j, hmem, s₁, s₂, hveq⟩
  · rintro ⟨i, j, hij, s₁, s₂, hveq⟩
    refine ⟨((i, j), (s₁, s₂)), ?_, hveq⟩
    simp [hij]

private lemma rootSystemD_elem_inner {n : ℕ} {i j : Fin n} (hij : i < j) (s₁ s₂ : Bool) :
    let v : EuclideanSpace ℝ (Fin n) :=
      (if s₁ then (1 : ℝ) else -1) • EuclideanSpace.single i 1 +
        (if s₂ then (1 : ℝ) else -1) • EuclideanSpace.single j 1
    ⟪v, v⟫ = 2 := by
  intro v
  exact (rootSystemD_isSpherical2Design n).1 v ((mem_rootSystemD_iff v).mpr ⟨i, j, hij, s₁, s₂,
      rfl⟩)

/-- The root system of `D₂₄⁺` is precisely `rootSystemD 24`. -/
theorem d24PlusLattice_rootSet_eq :
    rootSet d24PlusLattice = (rootSystemD 24 : Set (EuclideanSpace ℝ (Fin 24))) := by
  refine Set.ext fun v => ?_
  rw [rootSet, Set.mem_ofPred_eq, Finset.mem_coe, mem_rootSystemD_iff]
  constructor
  · rintro ⟨⟨x, m, hm, _hs, hxv⟩, hnorm⟩
    have hinner : ⟪v, v⟫ = ∑ k : Fin 24, v k ^ 2 := by
      rw [PiLp.inner_apply]
      simp [sq]
    have hsqR : (∑ k : Fin 24, ((x k : ℝ) ^ 2)) = 8 := by
      have h1 : ∑ k : Fin 24, v k ^ 2 = (∑ k : Fin 24, (x k : ℝ) ^ 2) / 4 := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [hxv k]
        ring
      linarith [hinner, h1, hnorm]
    have hsq : ∑ k : Fin 24, (x k) ^ 2 = 8 := by
      exact_mod_cast hsqR
    have hm_even : m % 2 = 0 := by
      by_contra hodd
      have hge : ∑ k : Fin 24, (1 : ℤ) ≤ ∑ k : Fin 24, (x k) ^ 2 := by
        refine Finset.sum_le_sum fun k _ => ?_
        have hmk := hm k
        have hxk : x k ≠ 0 := by omega
        rcases lt_or_gt_of_ne hxk with hlt | hgt <;> nlinarith
      simp at hge
      omega
    let y : Fin 24 → ℤ := fun k => x k / 2
    have hxy : ∀ k, x k = 2 * y k := fun k => by
      have hmk := hm k
      dsimp [y]
      omega
    have hysq : ∑ k : Fin 24, (y k) ^ 2 = 2 := by
      have h4 : ∑ k : Fin 24, (x k) ^ 2 = 4 * ∑ k : Fin 24, (y k) ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [hxy k]
        ring
      omega
    have hy_cases : ∀ k : Fin 24, y k = 0 ∨ y k = 1 ∨ y k = -1 := by
      intro k
      have hle : (y k) ^ 2 ≤ ∑ j : Fin 24, (y j) ^ 2 :=
        Finset.single_le_sum (f := fun j => (y j) ^ 2) (fun j _ => sq_nonneg (y j))
          (Finset.mem_univ k)
      have hle2 : (y k) ^ 2 ≤ 2 := by omega
      have hbound : -1 ≤ y k ∧ y k ≤ 1 := ⟨by nlinarith, by nlinarith⟩
      omega
    let S : Finset (Fin 24) := Finset.univ.filter fun k => y k ≠ 0
    have hScard : S.card = 2 := by
      have hsumS : ∑ k : Fin 24, (y k) ^ 2 = ∑ k ∈ S, (1 : ℤ) := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k => y k ≠ 0)]
        have hzero : ∑ k ∈ Finset.univ.filter (fun k => ¬ y k ≠ 0), (y k) ^ 2 = 0 := by
          refine Finset.sum_eq_zero fun k hk => ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hk
          simp [hk]
        rw [hzero, add_zero]
        refine Finset.sum_congr rfl fun k hk => ?_
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hk
        rcases hy_cases k with h0 | h1 | hm1
        · exact absurd h0 hk
        · simp [h1]
        · simp [hm1]
      have hcardZ : (S.card : ℤ) = 2 := by
        simpa [Finset.sum_const] using hsumS.symm.trans hysq
      exact_mod_cast hcardZ
    obtain ⟨a, b, hab, hSab⟩ := Finset.card_eq_two.mp hScard
    have hpair : ∃ i j : Fin 24, i < j ∧ S = {i, j} := by
      rcases lt_or_gt_of_ne hab with hlt | hgt
      · exact ⟨a, b, hlt, hSab⟩
      · exact ⟨b, a, hgt, by rw [hSab, Finset.pair_comm]⟩
    obtain ⟨i, j, hij, hSij⟩ := hpair
    have hiS : i ∈ S := by rw [hSij]; simp
    have hjS : j ∈ S := by rw [hSij]; simp
    have hyi : y i = 1 ∨ y i = -1 := by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hiS
      rcases hy_cases i with h0 | h1 | hm1
      · exact absurd h0 hiS
      · exact Or.inl h1
      · exact Or.inr hm1
    have hyj : y j = 1 ∨ y j = -1 := by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hjS
      rcases hy_cases j with h0 | h1 | hm1
      · exact absurd h0 hjS
      · exact Or.inl h1
      · exact Or.inr hm1
    let s₁ : Bool := decide (y i = 1)
    let s₂ : Bool := decide (y j = 1)
    refine ⟨i, j, hij, s₁, s₂, ?_⟩
    have hne : i ≠ j := ne_of_lt hij
    ext k
    have hvk : v k = (y k : ℝ) := by
      rw [hxv k, hxy k]
      push_cast
      ring
    rw [hvk]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, EuclideanSpace.single,
      PiLp.single_apply]
    by_cases hki : k = i
    · subst hki
      simp only [ite_eq_right hne, mul_zero, add_zero]
      rcases hyi with h | h <;> simp [s₁, h]
    · by_cases hkj : k = j
      · subst hkj
        simp only [ite_eq_right hki, mul_zero, zero_add]
        rcases hyj with h | h <;> simp [s₂, h]
      · simp only [ite_eq_right hki, ite_eq_right hkj, mul_zero, add_zero]
        have hkS : k ∉ S := by
          rw [hSij]
          simp [hki, hkj]
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hkS
        simp [hkS]
  · rintro ⟨i, j, hij, s₁, s₂, rfl⟩
    refine ⟨?_, rootSystemD_elem_inner hij s₁ s₂⟩
    have hne : i ≠ j := ne_of_lt hij
    let x : Fin 24 → ℤ := fun k =>
      if k = i then (if s₁ then 2 else -2)
      else if k = j then (if s₂ then 2 else -2)
      else 0
    refine ⟨x, 0, ?_, ?_, ?_⟩
    · intro k
      dsimp [x]
      split_ifs <;> decide
    · have hsum : ∑ k : Fin 24, x k = (if s₁ then 2 else -2) + (if s₂ then 2 else -2) := by
        have h1 : ∑ k : Fin 24, x k = ∑ k ∈ ({i, j} : Finset (Fin 24)), x k := by
          symm
          refine Finset.sum_subset (Finset.subset_univ _) fun k _ hk => ?_
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
          simp [x, hk.1, hk.2]
        rw [h1, Finset.sum_pair hne]
        simp [x, hne.symm]
      rw [hsum]
      cases s₁ <;> cases s₂ <;> decide
    · intro k
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, EuclideanSpace.single,
        PiLp.single_apply, x]
      by_cases hki : k = i
      · subst hki
        simp only [ite_eq_right hne, mul_zero, add_zero]
        cases s₁ <;> norm_num
      · by_cases hkj : k = j
        · subst hkj
          simp only [ite_eq_right hki, mul_zero, zero_add]
          cases s₂ <;> norm_num
        · simp [hki, hkj]

/-- The Leech lattice `Λ₂₄` and the Niemeier lattice `D₂₄⁺` are not isometric. -/
theorem leechLattice_not_isometric_d24PlusLattice :
    ¬ ∃ φ : EuclideanSpace ℝ (Fin 24) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 24),
      ∀ v, v ∈ leechLattice ↔ φ v ∈ d24PlusLattice := by
  rintro ⟨φ, hφ⟩
  let w : EuclideanSpace ℝ (Fin 24) :=
    WithLp.toLp 2 (fun i : Fin 24 => if i = 0 ∨ i = 1 then (1 : ℝ) else 0)
  have hw_mem : w ∈ d24PlusLattice := by
    refine ⟨fun i => if i = 0 ∨ i = 1 then 2 else 0, 0, ?_, ?_, ?_⟩
    · intro i
      by_cases h : i = 0 ∨ i = 1 <;> simp [h]
    · decide
    · intro i
      by_cases h : i = 0 ∨ i = 1 <;> simp [w, h]
  have hw_inner : ⟪w, w⟫ = 2 := by
    rw [PiLp.inner_apply]
    have hterm : ∀ i : Fin 24, ⟪w i, w i⟫ = if i = 0 ∨ i = 1 then (1 : ℝ) else 0 := by
      intro i
      by_cases h : i = 0 ∨ i = 1 <;> simp [w, h]
    simp only [hterm, Finset.sum_ite, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hcard : (Finset.univ.filter fun i : Fin 24 => i = 0 ∨ i = 1).card = 2 := by decide
    rw [hcard]
    norm_num
  have hw_norm : ‖w‖ ^ 2 = 2 := by
    rw [← real_inner_self_eq_norm_sq, hw_inner]
  have h_root : φ.symm w ∈ rootSet leechLattice := by
    refine ⟨(hφ (φ.symm w)).mpr (by simpa using hw_mem), ?_⟩
    simp [φ.symm.norm_map, hw_norm]
  rw [leechLattice_rootSet_empty] at h_root
  exact h_root

/-! ### Section 4: Niemeier–Venkov Classification Capstone Theorems -/

/-- **Niemeier–Venkov Root-Configuration Classification**: there are exactly 24 distinct Niemeier
root-system configurations (the empty root system plus the 23 uniform-Coxeter rank-24 ADE
configurations), every configuration satisfies `|R| = 24 * h` with positive norm-4 shell size
`196560 - 24 * |R|`, and all 23 nonempty configurations have square discriminant order and valid
glue-code generators in `niemeierGlueTable`. -/
theorem niemeier_venkov_root_config_classification :
    allNiemeierRootConfigs.length = 24 ∧
    allNiemeierRootConfigs.Nodup ∧
    (∀ cfg, cfg ∈ allNiemeierRootConfigs ↔
      cfg = none ∨ ∃ cs, cfg = some cs ∧ IsUniformCoxeterRank24 cs) ∧
    (∀ cfg ∈ allNiemeierRootConfigs,
      niemeierRootCount cfg = 24 * niemeierCoxeterNumber cfg ∧
      0 < niemeierNorm4Count cfg) ∧
    (niemeierGlueTable.map fun p => (p.1 : Multiset ADEType)) = niemeierConfigs ∧
    (∀ p ∈ niemeierGlueTable, IsRootFreeGlueGenerators p.1 p.2) := by
  refine ⟨allNiemeierRootConfigs_length_and_nodup.1,
    allNiemeierRootConfigs_length_and_nodup.2,
    mem_allNiemeierRootConfigs_iff,
    fun cfg hcfg => ⟨niemeierRootCount_eq_24_mul_coxeter cfg hcfg,
      (niemeierNorm4Count_pos cfg hcfg).1⟩,
    niemeierGlueTable_valid.1,
    niemeierGlueTable_valid.2⟩

/-- **Niemeier–Venkov Overlattice & Glue-Code Classification**: given an even root sublattice
`R ⊆ ℝ²⁴` and a self-dual isotropic glue code `C ≤ DiscGroup R`, there is a unique even unimodular
overlattice `L` of `R` with glue code `C` (namely `overlattice R C`), and `L` introduces no new
roots iff no nonzero coset in `C` contains a norm-2 vector. -/
theorem niemeier_venkov_overlattice_classification
    (R : Submodule ℤ (EuclideanSpace ℝ (Fin 24))) (hR : IsEvenLattice R)
    (C : Submodule ℤ (DiscGroup R)) (hiso : IsIsotropicCode R C) (hself : perpCode R C = C) :
    (∃! L : Submodule ℤ (EuclideanSpace ℝ (Fin 24)),
      R ≤ L ∧ IsEvenUnimodular L ∧ glueCode R L = C) ∧
    IsEvenUnimodular (overlattice R C) ∧
    (rootSet (overlattice R C) = rootSet R ↔
      ∀ g ∈ C, g ≠ 0 → ∀ x : dualLattice R,
        discMkQ R x = g → ⟪(x : EuclideanSpace ℝ (Fin 24)), x⟫ ≠ 2) := by
  exact ⟨unique_evenUnimodular_overlattice_of_glueCode hR C hiso hself,
    (isEvenUnimodular_overlattice_iff hR C).2 ⟨hiso, hself⟩,
    rootSet_overlattice_eq_iff hR C⟩

/-- **Niemeier–Venkov Rank-24 Existence & Dichotomy Capstone**: both branches of the rank-24 even
unimodular classification are realized in `ℝ²⁴` by non-isometric even unimodular lattices:
the rootless Leech lattice `Λ₂₄` (`rootSet = ∅`, configuration `none`) and the rootful Niemeier
lattice `D₂₄⁺` (`rootSet = rootSystemD 24`, configuration `some {D 24}`, forming a spherical
2-design of strength `92` on `ℝ²⁴`). -/
theorem niemeier_venkov_rank24_capstone :
    IsEvenUnimodular leechLattice ∧
    rootSet leechLattice = ∅ ∧
    IsEvenUnimodular d24PlusLattice ∧
    rootSet d24PlusLattice = (rootSystemD 24 : Set (EuclideanSpace ℝ (Fin 24))) ∧
    IsSpherical2DesignOn ⊤ (rootSystemD 24) (4 * ((24 : ℝ) - 1)) ∧
    (¬ ∃ φ : EuclideanSpace ℝ (Fin 24) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 24),
      ∀ v, v ∈ leechLattice ↔ φ v ∈ d24PlusLattice) ∧
    allNiemeierRootConfigs.length = 24 :=
  ⟨leechLattice_isEvenUnimodular,
    leechLattice_rootSet_empty,
    d24PlusLattice_isEvenUnimodular,
    d24PlusLattice_rootSet_eq,
    (rootSystemD_isSpherical2Design 24).2,
    leechLattice_not_isometric_d24PlusLattice,
    allNiemeierRootConfigs_length_and_nodup.1⟩

end PaperLib.LinearAlgebra.QuadraticForm.NiemeierRank24Fdn.NiemeierCapstone
