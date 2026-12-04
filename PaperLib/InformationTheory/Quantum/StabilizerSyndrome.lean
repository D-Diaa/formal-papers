module

public import PaperLib.InformationTheory.QuantumCode.PauliStabilizer

/-!
# Stabilizer Syndrome Cosets, Knill-Laflamme Conditions, and MLD/MLE Decoding

Develops the multi-qubit Pauli operator basis expansion, stabilizer centralizer characterization,
Knill-Laflamme quantum error correction criteria from stabilizer code distance, syndrome coset
algebra, and maximum-likelihood (MLD) / minimum-error (MLE) decoding invariance.

## Main declarations

* `QuantumCode.SatisfiesKnillLaflamme`: Knill-Laflamme error-correction condition
  `Π E_k† E_{k'} Π = c_{k k'} Π` with Hermitian `c`.
* `QuantumCode.pauliSyndrome`, `QuantumCode.syndromeCoset`, `QuantumCode.mldCosetProb`,
  `QuantumCode.IsMLDOptimal`, `QuantumCode.IsMLEOptimal`: syndrome maps, cosets, and decoding
  optimality predicates for multi-qubit stabilizer codes.
* `QuantumCode.pauli_operator_decomposition`: completeness of the `n`-qubit Pauli basis.
* `QuantumCode.isStabilizerSubgroup_iff_subset_centralizer`,
  `QuantumCode.stabilizerProjector_isHermitian`,
  `QuantumCode.stabilizer_knillLaflamme_of_distance`: stabilizer centralizer equivalence,
  projector Hermiticity, and distance sufficiency for Knill-Laflamme error correction.
* `QuantumCode.pauliSyndrome_mul`, `QuantumCode.syndromeCoset_conj_action`,
  `QuantumCode.syndromeCoset_diff_zero_syndrome`, `QuantumCode.mldCosetProb_mul_stabilizer`,
  `QuantumCode.isMLDOptimal_mul_stabilizer`, `QuantumCode.prob_le_mldCosetProb`: syndrome
  additivity, coset conjugation, and stabilizer invariance of MLD.
-/

public section
noncomputable section

namespace QuantumCode

open scoped BigOperators ComplexConjugate Matrix Pointwise
open Complex Matrix

section StabilizerSyndrome

private lemma eq_zero_or_one_zmod2 (z : ZMod 2) : z = 0 ∨ z = 1 := by
  rcases z with ⟨_ | _ | n, hn⟩
  · left; rfl
  · right; rfl
  · exact absurd hn (Nat.not_lt.mpr (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le n))))

private lemma sum_neg_one_pow_dotProduct {ι : Type*} [Fintype ι] [DecidableEq ι]
    (w : ι → ZMod 2) :
    ∑ b : ι → ZMod 2, (-1 : ℂ) ^ (b ⬝ᵥ w).val =
      if w = 0 then (2 ^ Fintype.card ι : ℂ) else 0 := by
  classical
  split_ifs with hw
  · subst hw
    simp [dotProduct]
  · obtain ⟨i₀, hi₀⟩ : ∃ i : ι, w i ≠ 0 := by
      by_contra h
      push Not at h
      exact hw (funext h)
    have hwi : w i₀ = 1 := by
      rcases eq_zero_or_one_zmod2 (w i₀) with h0 | h1
      · exact absurd h0 hi₀
      · exact h1
    let flip : (ι → ZMod 2) ≃ (ι → ZMod 2) := Equiv.addRight (Pi.single i₀ 1)
    have hsum :
        (∑ b : ι → ZMod 2, (-1 : ℂ) ^ (b ⬝ᵥ w).val) =
          ∑ b : ι → ZMod 2, (-1 : ℂ) ^ ((flip b) ⬝ᵥ w).val :=
      (Fintype.sum_equiv flip _ _ (fun _ ↦ rfl)).symm
    have hflip : ∀ b : ι → ZMod 2,
        (-1 : ℂ) ^ ((flip b) ⬝ᵥ w).val = -((-1 : ℂ) ^ (b ⬝ᵥ w).val) := by
      intro b
      have hd : (flip b) ⬝ᵥ w = b ⬝ᵥ w + 1 := by
        change (b + Pi.single i₀ 1) ⬝ᵥ w = b ⬝ᵥ w + 1
        rw [add_dotProduct]
        congr 1
        simp [dotProduct, Pi.single_apply, hwi]
      rw [hd]
      rcases eq_zero_or_one_zmod2 (b ⬝ᵥ w) with hz | ho
      · simp [hz, ZMod.val_one]
      · simp [ho, show (1 : ZMod 2) + 1 = 0 by decide, ZMod.val_one]
    simp_rw [hflip, Finset.sum_neg_distrib] at hsum
    have h2 : (2 : ℂ) * ∑ b : ι → ZMod 2, (-1 : ℂ) ^ (b ⬝ᵥ w).val = 0 := by
      rw [two_mul]
      nth_rw 2 [hsum]
      exact add_neg_cancel _
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num)

/-- Every `n`-qubit linear operator decomposes uniquely in the Pauli basis:
`E = 2⁻ⁿ ∑_{a,b} Tr(P_{a,b}† E) P_{a,b}`. -/
theorem pauli_operator_decomposition {ι : Type*} [Fintype ι] [DecidableEq ι]
    (E : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ) :
    ∑ a : ι → ZMod 2, ∑ b : ι → ZMod 2,
      ((2 ^ Fintype.card ι : ℂ)⁻¹ * ((Matrix.pauliOp a b)ᴴ * E).trace) •
        Matrix.pauliOp a b = E := by
  ext y x
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.trace, Matrix.diag,
    Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.pauliOp_apply]
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hinner : ∀ a : ι → ZMod 2,
      (∑ u : ι → ZMod 2, ∑ v : ι → ZMod 2, ∑ b : ι → ZMod 2,
        ((2 ^ Fintype.card ι : ℂ)⁻¹ *
          ((star (if v = u + a then (-1 : ℂ) ^ (b ⬝ᵥ u).val else 0)) * E v u)) *
          (if y = x + a then (-1 : ℂ) ^ (b ⬝ᵥ x).val else 0)) =
      if a = y - x then E (x + a) x else 0 := by
    intro a
    by_cases hyx : y = x + a
    · have ha : a = y - x := eq_sub_of_add_eq' hyx.symm
      simp only [show (a = y - x) ↔ True by simp [ha], ↓reduceIte]
      have hterm : ∀ u v : ι → ZMod 2,
          (∑ b : ι → ZMod 2, ((2 ^ Fintype.card ι : ℂ)⁻¹ *
            ((star (if v = u + a then (-1 : ℂ) ^ (b ⬝ᵥ u).val else 0)) * E v u)) *
            (if y = x + a then (-1 : ℂ) ^ (b ⬝ᵥ x).val else 0)) =
          if v = u + a then (if u = x then E v u else 0) else 0 := by
        intro u v
        simp only [hyx, ↓reduceIte]
        by_cases hvu : v = u + a
        · simp only [show (v = u + a) ↔ True by simp [hvu], ↓reduceIte]
          have hpull : ∀ b : ι → ZMod 2,
              ((2 ^ Fintype.card ι : ℂ)⁻¹ * (star ((-1 : ℂ) ^ (b ⬝ᵥ u).val) * E v u)) *
                (-1 : ℂ) ^ (b ⬝ᵥ x).val =
              ((2 ^ Fintype.card ι : ℂ)⁻¹ * E v u) * (-1 : ℂ) ^ (b ⬝ᵥ (u + x)).val := by
            intro b
            have hstar : star ((-1 : ℂ) ^ (b ⬝ᵥ u).val) = (-1 : ℂ) ^ (b ⬝ᵥ u).val := by simp
            have hparity : ∀ k : ℕ, (-1 : ℂ) ^ k = (-1 : ℂ) ^ (k % 2) := fun k ↦ by
              conv_lhs => rw [← Nat.div_add_mod k 2, pow_add, pow_mul]; simp
            rw [hstar]
            calc ((2 ^ Fintype.card ι : ℂ)⁻¹ * ((-1 : ℂ) ^ (b ⬝ᵥ u).val * E v u)) *
                  (-1 : ℂ) ^ (b ⬝ᵥ x).val
                = ((2 ^ Fintype.card ι : ℂ)⁻¹ * E v u) *
                    ((-1 : ℂ) ^ ((b ⬝ᵥ u).val + (b ⬝ᵥ x).val)) := by rw [pow_add]; ring
              _ = ((2 ^ Fintype.card ι : ℂ)⁻¹ * E v u) * (-1 : ℂ) ^ (b ⬝ᵥ (u + x)).val := by
                  rw [hparity ((b ⬝ᵥ u).val + (b ⬝ᵥ x).val), ← ZMod.val_add, ← dotProduct_add]
          simp_rw [hpull, ← Finset.mul_sum, sum_neg_one_pow_dotProduct]
          have hux : u + x = 0 ↔ u = x := by
            constructor
            · intro h; ext i
              have hi := congrFun h i
              rcases eq_zero_or_one_zmod2 (u i) with hu | hu <;>
                rcases eq_zero_or_one_zmod2 (x i) with hx | hx <;>
                simp_all
            · rintro rfl; ext i
              rcases eq_zero_or_one_zmod2 (u i) with hu | hu <;>
                simp [hu, show (1 : ZMod 2) + 1 = 0 by decide]
          rw [if_congr hux rfl rfl]
          split_ifs with hu
          · have h2 : (2 ^ Fintype.card ι : ℂ) ≠ 0 :=
              pow_ne_zero (Fintype.card ι) (by norm_num)
            field_simp [h2]
          · simp
        · simp [hvu]
      simp_rw [hterm]
      rw [Finset.sum_comm]
      calc ∑ v : ι → ZMod 2, ∑ u : ι → ZMod 2,
            (if v = u + a then if u = x then E v u else 0 else 0)
          = ∑ u : ι → ZMod 2, ∑ v : ι → ZMod 2,
              (if v = u + a then if u = x then E v u else 0 else 0) := Finset.sum_comm
        _ = ∑ u : ι → ZMod 2, (if u = x then E (u + a) u else 0) := by
            refine Finset.sum_congr rfl fun u _ ↦ by simp
        _ = E (x + a) x := by simp
    · have ha : a ≠ y - x := fun h ↦ hyx (eq_add_of_sub_eq' h.symm)
      simp [ha, hyx]
  calc ∑ b : ι → ZMod 2, ∑ a : ι → ZMod 2, ∑ u : ι → ZMod 2, ∑ v : ι → ZMod 2,
        ((2 ^ Fintype.card ι : ℂ)⁻¹ *
          ((star (if v = u + a then (-1 : ℂ) ^ (b ⬝ᵥ u).val else 0)) * E v u)) *
          (if y = x + a then (-1 : ℂ) ^ (b ⬝ᵥ x).val else 0)
      = ∑ a : ι → ZMod 2, ∑ b : ι → ZMod 2, ∑ u : ι → ZMod 2, ∑ v : ι → ZMod 2,
          ((2 ^ Fintype.card ι : ℂ)⁻¹ *
            ((star (if v = u + a then (-1 : ℂ) ^ (b ⬝ᵥ u).val else 0)) * E v u)) *
            (if y = x + a then (-1 : ℂ) ^ (b ⬝ᵥ x).val else 0) := Finset.sum_comm
    _ = ∑ a : ι → ZMod 2, ∑ u : ι → ZMod 2, ∑ v : ι → ZMod 2, ∑ b : ι → ZMod 2,
          ((2 ^ Fintype.card ι : ℂ)⁻¹ *
            ((star (if v = u + a then (-1 : ℂ) ^ (b ⬝ᵥ u).val else 0)) * E v u)) *
            (if y = x + a then (-1 : ℂ) ^ (b ⬝ᵥ x).val else 0) := by
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        calc ∑ b, ∑ u, ∑ v, _ = ∑ u, ∑ b, ∑ v, _ := Finset.sum_comm
          _ = ∑ u, ∑ v, ∑ b, _ := Finset.sum_congr rfl fun u _ ↦ Finset.sum_comm
    _ = ∑ a : ι → ZMod 2, (if a = y - x then E (x + a) x else 0) :=
        Finset.sum_congr rfl fun a _ ↦ hinner a
    _ = E y x := by simp [add_sub_cancel]

/-- Knill-Laflamme quantum error correction condition for a code projector `Π` and error family
`{E_k}_{k ∈ κ}`: `Π E_k† E_{k'} Π = c_{k k'} Π` for a Hermitian matrix `c`. -/
def SatisfiesKnillLaflamme {α κ : Type*} [Fintype α]
    (proj : Matrix α α ℂ) (E : κ → Matrix α α ℂ) : Prop :=
  ∃ c : Matrix κ κ ℂ, c.IsHermitian ∧ ∀ k k', proj * (E k)ᴴ * E k' * proj = c k k' • proj

theorem satisfiesKnillLaflamme_def {α κ : Type*} [Fintype α]
    (proj : Matrix α α ℂ) (E : κ → Matrix α α ℂ) :
    SatisfiesKnillLaflamme proj E ↔
      ∃ c : Matrix κ κ ℂ, c.IsHermitian ∧
        ∀ k k', proj * (E k)ᴴ * E k' * proj = c k k' • proj := by rfl

/-- Stabilizer abelianness equivalence: `S` is a stabilizer subgroup iff `S ≤ pauliGroup ι`,
`S` lies in its own centralizer inside `pauliGroup ι`, and `-I ∉ S`. -/
theorem isStabilizerSubgroup_iff_subset_centralizer {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Subgroup (Matrix.unitaryGroup (ι → ZMod 2) ℂ)) :
    IsStabilizerSubgroup S ↔
      S ≤ Matrix.pauliGroup ι ∧
        S.subgroupOf (Matrix.pauliGroup ι) ≤
          Subgroup.centralizer (S.subgroupOf (Matrix.pauliGroup ι) : Set (Matrix.pauliGroup ι)) ∧
        negOneUnitary ι ∉ S := by
  rw [isStabilizerSubgroup_def]
  constructor
  · rintro ⟨hP, hcomm, hneg⟩
    refine ⟨hP, ?_, hneg⟩
    intro P hPS
    rw [Subgroup.mem_centralizer_iff]
    intro Q hQS
    have hUV := hcomm Q.1 hQS P.1 hPS
    exact Subtype.ext hUV
  · rintro ⟨hP, hcent, hneg⟩
    refine ⟨hP, ?_, hneg⟩
    intro U hU V hV
    have hmem := hcent (show (⟨V, hP hV⟩ : Matrix.pauliGroup ι) ∈
      S.subgroupOf (Matrix.pauliGroup ι) from hV)
    rw [Subgroup.mem_centralizer_iff] at hmem
    have hUV := hmem ⟨U, hP hU⟩ hU
    exact congrArg Subtype.val hUV

/-- Hermiticity `Π_C† = Π_C` of the stabilizer code projector. -/
theorem stabilizerProjector_isHermitian {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Subgroup (Matrix.unitaryGroup (ι → ZMod 2) ℂ)} (hS : IsStabilizerSubgroup S) :
    (stabilizerProjector S).IsHermitian := by
  have : Finite S := hS.finite
  have hfin : (S : Set (Matrix.unitaryGroup (ι → ZMod 2) ℂ)).Finite := Set.toFinite _
  change (stabilizerProjector S)ᴴ = stabilizerProjector S
  rw [stabilizerProjector_eq_sum hfin]
  rw [Matrix.conjTranspose_smul, star_inv₀, star_natCast, Matrix.conjTranspose_sum]
  congr 1
  refine Finset.sum_congr rfl fun U hU ↦ ?_
  exact (hS.isHermitian (hfin.mem_toFinset.mp hU)).eq

private lemma stabilizerProjector_mul_mem {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Subgroup (Matrix.unitaryGroup (ι → ZMod 2) ℂ)} (hS : IsStabilizerSubgroup S)
    {V : Matrix.unitaryGroup (ι → ZMod 2) ℂ} (hV : V ∈ S) :
    stabilizerProjector S * V.1 = stabilizerProjector S := by
  have : Finite S := hS.finite
  have hfin : (S : Set (Matrix.unitaryGroup (ι → ZMod 2) ℂ)).Finite := Set.toFinite _
  have hL := mul_stabilizerProjector_eq_self hfin hV
  have hH := (stabilizerProjector_isHermitian hS).eq
  have hVH : V.1ᴴ = V.1 := (hS.isHermitian hV).eq
  calc stabilizerProjector S * V.1
      = (stabilizerProjector S)ᴴ * V.1ᴴ := by rw [hH, hVH]
    _ = (V.1 * stabilizerProjector S)ᴴ := (Matrix.conjTranspose_mul V.1 _).symm
    _ = (stabilizerProjector S)ᴴ := by rw [hL]
    _ = stabilizerProjector S := hH

/-- Knill-Laflamme quantum error correction conditions from stabilizer code distance: any family
`{E_k}` of Pauli errors whose products `E_k† E_{k'}` have Pauli weight strictly below
`stabilizerMinDist S` satisfies `Π_C E_k† E_{k'} Π_C = c_{k k'} Π_C` with Hermitian `c`. -/
theorem stabilizer_knillLaflamme_of_distance {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    {S : Subgroup (Matrix.unitaryGroup (ι → ZMod 2) ℂ)} (hS : IsStabilizerSubgroup S)
    (E : κ → Matrix.pauliGroup ι)
    (hdist : ∀ k k', pauliWeight ((E k)⁻¹ * E k') < stabilizerMinDist S) :
    SatisfiesKnillLaflamme (stabilizerProjector S) (fun k ↦ (E k).1.1) := by
  rw [satisfiesKnillLaflamme_def]
  have : Finite S := hS.finite
  have hfin : (S : Set (Matrix.unitaryGroup (ι → ZMod 2) ℂ)).Finite := Set.toFinite _
  have hpair : ∀ k k', ∃ α : ℂ,
      stabilizerProjector S * ((E k).1.1)ᴴ * (E k').1.1 * stabilizerProjector S =
        α • stabilizerProjector S := by
    intro k k'
    let U : Matrix.pauliGroup ι := (E k)⁻¹ * E k'
    have hU_eq : ((E k).1.1)ᴴ * (E k').1.1 = U.1.1 := by
      have hstar : ((E k)⁻¹ : Matrix.pauliGroup ι).1 = star (E k).1 := rfl
      have hmul : U.1.1 = ((E k)⁻¹ : Matrix.pauliGroup ι).1.1 * (E k').1.1 := rfl
      rw [hmul, hstar, Unitary.coe_star, Matrix.star_eq_conjTranspose]
    rw [Matrix.mul_assoc (stabilizerProjector S), hU_eq]
    by_cases hnorm :
        U ∈ Subgroup.normalizer (S.subgroupOf (Matrix.pauliGroup ι) : Set (Matrix.pauliGroup ι))
    · have hmem : U ∈ Subgroup.center (Matrix.pauliGroup ι) ⊔
          S.subgroupOf (Matrix.pauliGroup ι) := by
        by_contra hnot
        have hle := stabilizerMinDist_le hnorm hnot
        exact absurd hle (not_le_of_gt (hdist k k'))
      rw [mem_center_sup_subgroupOf_iff] at hmem
      rcases hmem with ⟨r, V, hVS, hUV⟩
      refine ⟨Complex.I ^ r.val, ?_⟩
      rw [hUV, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc (stabilizerProjector S),
        mul_stabilizerProjector_eq_self hfin hVS,
        stabilizerProjector_mul_self hS.finite]
    · rw [hS.mem_normalizer_iff_commute] at hnorm
      push Not at hnorm
      rcases hnorm with ⟨V, hVS, hne⟩
      have hcomm := Matrix.pauliGroup_mul_comm U ⟨V, hS.1 hVS⟩
      have hsp_ne : symplecticPairing
          (Matrix.pauliSymplecticRepr U).1 (Matrix.pauliSymplecticRepr U).2
          (Matrix.pauliSymplecticRepr (⟨V, hS.1 hVS⟩ : Matrix.pauliGroup ι)).1
          (Matrix.pauliSymplecticRepr (⟨V, hS.1 hVS⟩ : Matrix.pauliGroup ι)).2 ≠ 0 := by
        intro hz
        rw [hz, ZMod.val_zero, pow_zero, one_smul] at hcomm
        exact hne (Subtype.ext hcomm)
      have hsp_one : symplecticPairing
          (Matrix.pauliSymplecticRepr U).1 (Matrix.pauliSymplecticRepr U).2
          (Matrix.pauliSymplecticRepr (⟨V, hS.1 hVS⟩ : Matrix.pauliGroup ι)).1
          (Matrix.pauliSymplecticRepr (⟨V, hS.1 hVS⟩ : Matrix.pauliGroup ι)).2 = 1 := by
        rcases eq_zero_or_one_zmod2 (symplecticPairing
            (Matrix.pauliSymplecticRepr U).1 (Matrix.pauliSymplecticRepr U).2
            (Matrix.pauliSymplecticRepr (⟨V, hS.1 hVS⟩ : Matrix.pauliGroup ι)).1
            (Matrix.pauliSymplecticRepr (⟨V, hS.1 hVS⟩ : Matrix.pauliGroup ι)).2) with h0 | h1
        · exact absurd h0 hsp_ne
        · exact h1
      rw [hsp_one, ZMod.val_one, pow_one, neg_smul, one_smul] at hcomm
      have hzero : stabilizerProjector S * U.1.1 * stabilizerProjector S =
          -(stabilizerProjector S * U.1.1 * stabilizerProjector S) := by
        calc stabilizerProjector S * U.1.1 * stabilizerProjector S
            = stabilizerProjector S * U.1.1 *
                (V.1 * stabilizerProjector S) := by
                rw [mul_stabilizerProjector_eq_self hfin hVS]
          _ = stabilizerProjector S * (U.1.1 * V.1) * stabilizerProjector S := by
                simp only [Matrix.mul_assoc]
          _ = stabilizerProjector S * (-(V.1 * U.1.1)) * stabilizerProjector S := by
                rw [hcomm]
          _ = -(stabilizerProjector S * V.1 * U.1.1 * stabilizerProjector S) := by
                simp [Matrix.mul_assoc]
          _ = -(stabilizerProjector S * U.1.1 * stabilizerProjector S) := by
                rw [stabilizerProjector_mul_mem hS hVS]
      have hadd : (2 : ℂ) •
          (stabilizerProjector S * U.1.1 * stabilizerProjector S) = 0 := by
        rw [two_smul]
        nth_rw 2 [hzero]
        exact add_neg_cancel _
      have hmat0 : stabilizerProjector S * U.1.1 * stabilizerProjector S = 0 :=
        smul_eq_zero.mp hadd |>.resolve_left (by norm_num)
      refine ⟨0, ?_⟩
      simpa using hmat0
  by_cases hproj0 : stabilizerProjector S = 0
  · refine ⟨0, Matrix.isHermitian_zero, fun k k' ↦ ?_⟩
    simp [hproj0]
  · choose c hc using hpair
    let cM : Matrix κ κ ℂ := c
    refine ⟨cM, ?_, hc⟩
    change cMᴴ = cM
    ext k k'
    rw [Matrix.conjTranspose_apply]
    have hleft : (star (cM k' k)) • stabilizerProjector S =
        (cM k k') • stabilizerProjector S := by
      have hH := (stabilizerProjector_isHermitian hS).eq
      calc (star (cM k' k)) • stabilizerProjector S
          = ((cM k' k) • stabilizerProjector S)ᴴ := by
            rw [Matrix.conjTranspose_smul, hH]
        _ = (stabilizerProjector S * ((E k').1.1)ᴴ * (E k).1.1 *
              stabilizerProjector S)ᴴ := by rw [← hc k' k]
        _ = stabilizerProjector S * ((E k).1.1)ᴴ * (E k').1.1 *
              stabilizerProjector S := by
            simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hH,
              Matrix.mul_assoc]
        _ = (cM k k') • stabilizerProjector S := hc k k'
    obtain ⟨i, j, hij⟩ : ∃ i j, stabilizerProjector S i j ≠ 0 := by
      by_contra h
      push Not at h
      exact hproj0 (Matrix.ext fun i j ↦ h i j)
    have hij_eq := congrFun (congrFun hleft i) j
    simp only [Matrix.smul_apply, smul_eq_mul] at hij_eq
    exact mul_right_cancel₀ hij hij_eq

/-- Commutation syndrome of a Pauli operator `P` against stabilizer generators
`g : r → pauliGroup ι`: coordinate `i` is `0` when `g i` and `P` commute and `1` when they
anticommute. -/
def pauliSyndrome {ι r : Type*} [Fintype ι] [DecidableEq ι]
    (g : r → Matrix.pauliGroup ι) (P : Matrix.pauliGroup ι) (i : r) : ZMod 2 :=
  symplecticPairing (Matrix.pauliSymplecticRepr (g i)).1
    (Matrix.pauliSymplecticRepr (g i)).2 (Matrix.pauliSymplecticRepr P).1
    (Matrix.pauliSymplecticRepr P).2

theorem pauliSyndrome_def {ι r : Type*} [Fintype ι] [DecidableEq ι]
    (g : r → Matrix.pauliGroup ι) (P : Matrix.pauliGroup ι) :
    pauliSyndrome g P = fun i ↦
      symplecticPairing (Matrix.pauliSymplecticRepr (g i)).1
        (Matrix.pauliSymplecticRepr (g i)).2 (Matrix.pauliSymplecticRepr P).1
        (Matrix.pauliSymplecticRepr P).2 := by rfl

@[simp]
theorem pauliSyndrome_apply {ι r : Type*} [Fintype ι] [DecidableEq ι]
    (g : r → Matrix.pauliGroup ι) (P : Matrix.pauliGroup ι) (i : r) :
    pauliSyndrome g P i =
      symplecticPairing (Matrix.pauliSymplecticRepr (g i)).1
        (Matrix.pauliSymplecticRepr (g i)).2 (Matrix.pauliSymplecticRepr P).1
        (Matrix.pauliSymplecticRepr P).2 := by rfl

/-- Syndrome-shifted stabilizer coset `S(s) = {P | pauliSyndrome g P = s}`. -/
def syndromeCoset {ι r : Type*} [Fintype ι] [DecidableEq ι]
    (g : r → Matrix.pauliGroup ι) (s : r → ZMod 2) : Set (Matrix.pauliGroup ι) :=
  {P : Matrix.pauliGroup ι | pauliSyndrome g P = s}

theorem syndromeCoset_def {ι r : Type*} [Fintype ι] [DecidableEq ι]
    (g : r → Matrix.pauliGroup ι) (s : r → ZMod 2) :
    syndromeCoset g s = {P : Matrix.pauliGroup ι | pauliSyndrome g P = s} := by rfl

@[simp]
theorem mem_syndromeCoset_iff {ι r : Type*} [Fintype ι] [DecidableEq ι]
    (g : r → Matrix.pauliGroup ι) (s : r → ZMod 2) (P : Matrix.pauliGroup ι) :
    P ∈ syndromeCoset g s ↔ pauliSyndrome g P = s := by rfl

/-- Maximum-likelihood coset probability `∑_{s ∈ S₀} p(P_r * L * s)` for a logical
representative `L` and pure-error representative `P_r`. -/
def mldCosetProb {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S₀ : Subgroup (Matrix.pauliGroup ι))
    (p : Matrix.pauliGroup ι → ℝ) (P_r L : Matrix.pauliGroup ι) : ℝ :=
  ∑' s : S₀, p (P_r * L * s.1)

theorem mldCosetProb_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S₀ : Subgroup (Matrix.pauliGroup ι))
    (p : Matrix.pauliGroup ι → ℝ) (P_r L : Matrix.pauliGroup ι) :
    mldCosetProb S₀ p P_r L = ∑' s : S₀, p (P_r * L * s.1) := by rfl

/-- Maximum-likelihood decoding (`MLD`) optimality predicate over logical normalizer cosets of
`S₀`. -/
def IsMLDOptimal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S₀ : Subgroup (Matrix.pauliGroup ι))
    (p : Matrix.pauliGroup ι → ℝ) (P_r L_opt : Matrix.pauliGroup ι) : Prop :=
  L_opt ∈ Subgroup.normalizer (S₀ : Set (Matrix.pauliGroup ι)) ∧
    ∀ L ∈ Subgroup.normalizer (S₀ : Set (Matrix.pauliGroup ι)),
      mldCosetProb S₀ p P_r L ≤ mldCosetProb S₀ p P_r L_opt

theorem isMLDOptimal_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S₀ : Subgroup (Matrix.pauliGroup ι))
    (p : Matrix.pauliGroup ι → ℝ) (P_r L_opt : Matrix.pauliGroup ι) :
    IsMLDOptimal S₀ p P_r L_opt ↔
      L_opt ∈ Subgroup.normalizer (S₀ : Set (Matrix.pauliGroup ι)) ∧
        ∀ L ∈ Subgroup.normalizer (S₀ : Set (Matrix.pauliGroup ι)),
          mldCosetProb S₀ p P_r L ≤ mldCosetProb S₀ p P_r L_opt := by rfl

/-- Minimum-error decoding (`MLE`) optimality predicate over the syndrome coset `syndromeCoset g s`.
-/
def IsMLEOptimal {ι r : Type*} [Fintype ι] [DecidableEq ι]
    (g : r → Matrix.pauliGroup ι) (s : r → ZMod 2)
    (p : Matrix.pauliGroup ι → ℝ) (P_opt : Matrix.pauliGroup ι) : Prop :=
  P_opt ∈ syndromeCoset g s ∧ ∀ P ∈ syndromeCoset g s, p P ≤ p P_opt

theorem isMLEOptimal_def {ι r : Type*} [Fintype ι] [DecidableEq ι]
    (g : r → Matrix.pauliGroup ι) (s : r → ZMod 2)
    (p : Matrix.pauliGroup ι → ℝ) (P_opt : Matrix.pauliGroup ι) :
    IsMLEOptimal g s p P_opt ↔
      P_opt ∈ syndromeCoset g s ∧ ∀ P ∈ syndromeCoset g s, p P ≤ p P_opt := by rfl

/-- Syndrome additivity under Pauli group multiplication. -/
theorem pauliSyndrome_mul {ι r : Type*} [Fintype ι] [DecidableEq ι]
    (g : r → Matrix.pauliGroup ι) (P Q : Matrix.pauliGroup ι) :
    pauliSyndrome g (P * Q) = pauliSyndrome g P + pauliSyndrome g Q := by
  ext i
  simp only [pauliSyndrome_def, Pi.add_apply, Matrix.pauliSymplecticRepr_mul, Prod.fst_add,
    Prod.snd_add, symplecticPairing_def, dotProduct_add]
  ring_nf

/-- Destabilizer conjugation of syndrome cosets: if `P ∈ syndromeCoset g s`, then
`P * g i * P⁻¹ = (-1)^{s i} • g i` for every generator `g i`. -/
theorem syndromeCoset_conj_action {ι r : Type*} [Fintype ι] [DecidableEq ι]
    {g : r → Matrix.pauliGroup ι} {s : r → ZMod 2} {P : Matrix.pauliGroup ι}
    (hP : P ∈ syndromeCoset g s) (i : r) :
    ((P * g i * P⁻¹ : Matrix.pauliGroup ι) : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ) =
      ((-1 : ℂ) ^ (s i).val) • ((g i : Matrix.pauliGroup ι) :
        Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ) := by
  rw [mem_syndromeCoset_iff] at hP
  have hsi : pauliSyndrome g P i = s i := congrFun hP i
  rw [pauliSyndrome_apply] at hsi
  have hcomm := Matrix.pauliGroup_mul_comm (g i) P
  rw [hsi] at hcomm
  have hPinv : (P⁻¹.1.1 : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ) * P.1.1 = 1 ∧
      P.1.1 * (P⁻¹.1.1 : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ) = 1 := by
    have hi1 : (P⁻¹ * P).1.1 = 1 := by rw [inv_mul_cancel]; rfl
    have hi2 : (P * P⁻¹).1.1 = 1 := by rw [mul_inv_cancel]; rfl
    exact ⟨hi1, hi2⟩
  have h1 : P.1.1 * (g i).1.1 =
      ((-1 : ℂ) ^ (s i).val) • ((g i).1.1 * P.1.1) := by
    calc P.1.1 * (g i).1.1
        = ((-1 : ℂ) ^ (s i).val * (-1 : ℂ) ^ (s i).val) •
            (P.1.1 * (g i).1.1) := by
          have hsq : (-1 : ℂ) ^ (s i).val * (-1 : ℂ) ^ (s i).val = 1 := by
            rcases eq_zero_or_one_zmod2 (s i) with hs | hs <;> simp [hs, ZMod.val_one]
          rw [hsq, one_smul]
      _ = ((-1 : ℂ) ^ (s i).val) •
            (((-1 : ℂ) ^ (s i).val) • (P.1.1 * (g i).1.1)) := by
          rw [smul_smul]
      _ = ((-1 : ℂ) ^ (s i).val) • ((g i).1.1 * P.1.1) := by
          rw [← hcomm]
  change P.1.1 * (g i).1.1 * P⁻¹.1.1 = ((-1 : ℂ) ^ (s i).val) • (g i).1.1
  rw [h1, Matrix.smul_mul, Matrix.mul_assoc, hPinv.2, Matrix.mul_one]

/-- Coset difference property: any two Pauli operators with the same syndrome `s` differ by a
zero-syndrome operator `P_r⁻¹ * Q ∈ syndromeCoset g 0`. -/
theorem syndromeCoset_diff_zero_syndrome {ι r : Type*} [Fintype ι] [DecidableEq ι]
    {g : r → Matrix.pauliGroup ι} {s : r → ZMod 2} {P_r Q : Matrix.pauliGroup ι}
    (hPr : P_r ∈ syndromeCoset g s) (hQ : Q ∈ syndromeCoset g s) :
    P_r⁻¹ * Q ∈ syndromeCoset g 0 := by
  rw [mem_syndromeCoset_iff] at hPr hQ ⊢
  have hinv : pauliSyndrome g P_r⁻¹ = -pauliSyndrome g P_r := by
    have hz : pauliSyndrome g (P_r * P_r⁻¹) = 0 := by
      ext i; simp [pauliSyndrome_apply, symplecticPairing_def]
    rw [pauliSyndrome_mul] at hz
    exact eq_neg_of_add_eq_zero_right hz
  rw [pauliSyndrome_mul, hinv, hPr, hQ, neg_add_cancel]

/-- Stabilizer invariance of the MLD coset probability `mldCosetProb`. -/
theorem mldCosetProb_mul_stabilizer {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S₀ : Subgroup (Matrix.pauliGroup ι))
    (p : Matrix.pauliGroup ι → ℝ) (P_r L : Matrix.pauliGroup ι) {s : Matrix.pauliGroup ι}
    (hs : s ∈ S₀) :
    mldCosetProb S₀ p P_r (L * s) = mldCosetProb S₀ p P_r L := by
  rw [mldCosetProb_def, mldCosetProb_def]
  let e : S₀ ≃ S₀ := Equiv.mulLeft ⟨s, hs⟩
  calc ∑' x : S₀, p (P_r * (L * s) * x.1)
      = ∑' x : S₀, p (P_r * L * (e x).1) := by
        refine tsum_congr fun x ↦ ?_
        have hmul : P_r * (L * s) * x.1 = P_r * L * (e x).1 := by
          change P_r * (L * s) * x.1 = P_r * L * (s * x.1)
          simp only [mul_assoc]
        rw [hmul]
    _ = ∑' y : S₀, p (P_r * L * y.1) := e.tsum_eq (fun y ↦ p (P_r * L * y.1))

/-- Maximum-likelihood decoding optimality is invariant under multiplication by stabilizers
`s ∈ S₀`. -/
theorem isMLDOptimal_mul_stabilizer {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S₀ : Subgroup (Matrix.pauliGroup ι))
    (p : Matrix.pauliGroup ι → ℝ) (P_r L_opt : Matrix.pauliGroup ι) {s : Matrix.pauliGroup ι}
    (hs : s ∈ S₀) (hopt : IsMLDOptimal S₀ p P_r L_opt) :
    IsMLDOptimal S₀ p P_r (L_opt * s) := by
  rw [isMLDOptimal_def] at hopt ⊢
  have hs_norm : s ∈ Subgroup.normalizer (S₀ : Set (Matrix.pauliGroup ι)) := by
    rw [Subgroup.mem_normalizer_iff]
    intro t
    constructor
    · intro ht
      exact S₀.mul_mem (S₀.mul_mem hs ht) (S₀.inv_mem hs)
    · intro hst
      have h1 : s⁻¹ * (s * t * s⁻¹) * s ∈ S₀ := S₀.mul_mem (S₀.mul_mem (S₀.inv_mem hs) hst) hs
      simpa [mul_assoc] using h1
  refine ⟨Subgroup.mul_mem _ hopt.1 hs_norm, fun L hL ↦ ?_⟩
  rw [mldCosetProb_mul_stabilizer S₀ p P_r L_opt hs]
  exact hopt.2 L hL

/-- For nonnegative error weights `p ≥ 0`, every single-term likelihood `p (P_r * L)` is bounded
above by the MLD coset sum `mldCosetProb S₀ p P_r L`. -/
theorem prob_le_mldCosetProb {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S₀ : Subgroup (Matrix.pauliGroup ι)) [Finite S₀]
    {p : Matrix.pauliGroup ι → ℝ} (hp : ∀ P, 0 ≤ p P) (P_r L : Matrix.pauliGroup ι) :
    p (P_r * L) ≤ mldCosetProb S₀ p P_r L := by
  rw [mldCosetProb_def]
  let : Fintype S₀ := Fintype.ofFinite S₀
  rw [tsum_eq_sum (s := Finset.univ) (fun _ h ↦ absurd (Finset.mem_univ _) h)]
  have h1 : (1 : S₀) ∈ (Finset.univ : Finset S₀) := Finset.mem_univ 1
  calc p (P_r * L) = p (P_r * L * (1 : S₀).1) := by simp
    _ ≤ ∑ x : S₀, p (P_r * L * x.1) :=
        Finset.single_le_sum (fun x _ ↦ hp (P_r * L * x.1)) h1

end StabilizerSyndrome

end QuantumCode

end
