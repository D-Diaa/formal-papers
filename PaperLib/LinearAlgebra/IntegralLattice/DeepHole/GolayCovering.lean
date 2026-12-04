module

public import TauCeti.LinearAlgebra.IntegralLattice.Rank24.Leech.Basic
public import TauCeti.InformationTheory.Coding.Binary.Golay.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.InformationTheory.Hamming
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic
import TauCeti.LinearAlgebra.IntegralLattice.ConstructionB.Golay
import TauCeti.LinearAlgebra.IntegralLattice.Rank24.Leech.Minimum
import TauCeti.LinearAlgebra.IntegralLattice.Rank24.Leech.ModTwo

/-!
# Binary Golay Code Covering Radii and Mod-`2` Leech Coset Bounds

This file proves the covering-radius properties of the extended binary Golay code `G₂₄` and
deduces that every vector `z ∈ Λ` in the Leech lattice satisfies `‖z - 2 x‖² ≤ 8` for some `x ∈ Λ`.

## Main results

* `PaperLib.LinearAlgebra.IntegralLattice.DeepHole.exists_hammingDist_le_four`
* `PaperLib.LinearAlgebra.IntegralLattice.DeepHole.exists_hammingDist_compl_octad_le_two`
* `PaperLib.LinearAlgebra.IntegralLattice.DeepHole.exists_eq_on_compl_dodecad`
* `PaperLib.LinearAlgebra.IntegralLattice.DeepHole.exists_norm_sub_two_smul_le_eight`

## References

* J. H. Conway, R. A. Parker, and N. J. A. Sloane,
  *The covering radius of the Leech lattice*,
  Proc. R. Soc. Lond. A 380 (1982), 261–290, Section 2.
-/

namespace PaperLib.LinearAlgebra.IntegralLattice.DeepHole

open TauCeti

/-! ## Golay code covering radii -/

private theorem zmod2_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a <;> first | exact Or.inl rfl | exact Or.inr rfl

private theorem zmod2_ne_zero_iff (a : ZMod 2) : a ≠ 0 ↔ a = 1 := by
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;> simp

private theorem zmod2_vec_sub_eq_add {n : ℕ} (u v : Fin n → ZMod 2) : u - v = u + v := by
  ext i; exact CharTwo.sub_eq_add (u i) (v i)

private theorem hammingNorm_add_eq_hammingDist {n : ℕ} (u v : Fin n → ZMod 2) :
    hammingNorm (u + v) = hammingDist u v := by
  rw [hammingDist_eq_hammingNorm]
  have h : -u + v = u + v := by
    ext i; rcases zmod2_eq_zero_or_one (u i) with hu | hu <;>
      rcases zmod2_eq_zero_or_one (v i) with hv | hv <;> simp [hu, hv, CharTwo.add_self_eq_zero]
  rw [h]

private theorem hammingNorm_sub_le_add {n : ℕ} (u v : Fin n → ZMod 2) :
    hammingNorm (u - v) ≤ hammingNorm u + hammingNorm v := by
  have h1 := hammingDist_triangle u 0 v
  rw [hammingDist_zero_right, hammingDist_zero_left, hammingDist_eq_hammingNorm] at h1
  have h2 : -u + v = -(u - v) := by abel
  rw [h2, hammingNorm_neg] at h1
  exact h1

private theorem int_modEq_sum {ι : Type*} (s : Finset ι) {f g : ι → ℤ} {n : ℤ}
    (h : ∀ i ∈ s, f i ≡ g i [ZMOD n]) : ∑ i ∈ s, f i ≡ ∑ i ∈ s, g i [ZMOD n] := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a t)).add (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

private theorem sum_zmod2_val {n : ℕ} (v : Fin n → ZMod 2) :
    ∑ i : Fin n, ((v i).val : ℤ) = (hammingNorm v : ℤ) := by
  classical
  rw [hammingNorm, Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rcases zmod2_eq_zero_or_one (v i) with h | h <;> simp [h, ZMod.val_one]

private theorem allOnes_mem_golay : (fun _ : Fin 24 ↦ (1 : ZMod 2)) ∈ BinaryGolay.code := by
  rw [← BinaryGolay.euclideanDual_code, Submodule.mem_euclideanDual]
  intro d hd
  have hev : Even (hammingNorm d) :=
    BinaryCode.isEven_iff.mp BinaryGolay.isDoublyEven_code.isEven d hd
  have hdot : d ⬝ᵥ (fun _ : Fin 24 ↦ (1 : ZMod 2)) = (hammingNorm d : ZMod 2) := by
    simp only [dotProduct, mul_one, hammingNorm, Finset.card_eq_sum_ones, Nat.cast_sum,
      Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rcases zmod2_eq_zero_or_one (d i) with h | h <;> simp [h]
  rw [hdot]; rcases hev with ⟨k, hk⟩; rw [hk]; simp [CharTwo.add_self_eq_zero]

private theorem hammingNorm_eq_card_filter (v : Fin 24 → ZMod 2) :
    hammingNorm v = (Finset.univ.filter fun i ↦ v i ≠ 0).card := rfl

private theorem card_filter_hammingNorm_eq {n : ℕ} (k : ℕ) :
    (Finset.univ.filter fun v : Fin n → ZMod 2 ↦ hammingNorm v = k).card = n.choose k := by
  classical
  let f : (Fin n → ZMod 2) → Finset (Fin n) := fun v ↦ Finset.univ.filter fun i ↦ v i ≠ 0
  have hbij : Finset.card (Finset.univ.filter fun v : Fin n → ZMod 2 ↦ hammingNorm v = k) =
      Finset.card (Finset.powersetCard k (Finset.univ : Finset (Fin n))) := by
    refine Finset.card_bij (fun v _ ↦ f v) ?_ ?_ ?_
    · intro v hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
      exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hv⟩
    · intro u _ v _ huv
      ext i
      have hi : (i ∈ f u) ↔ (i ∈ f v) := by rw [huv]
      simp only [f, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      rcases zmod2_eq_zero_or_one (u i) with hu | hu <;>
        rcases zmod2_eq_zero_or_one (v i) with hv | hv <;> simp_all
    · intro s hs
      rw [Finset.mem_powersetCard] at hs
      refine ⟨fun i ↦ if i ∈ s then 1 else 0, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have heq : (Finset.univ.filter fun i ↦ (if i ∈ s then (1 : ZMod 2) else 0) ≠ 0) = s := by
          ext i
          by_cases hi : i ∈ s <;> simp [hi]
        simpa [hammingNorm, heq] using hs.2
      · ext i
        by_cases hi : i ∈ s <;> simp [f, hi]
  rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

private theorem disjoint_supp_of_hammingNorm_add_ge {n : ℕ} {u v : Fin n → ZMod 2} {k : ℕ}
    (hu : hammingNorm u = k) (hv : hammingNorm v = k) (hadd : 2 * k ≤ hammingNorm (u + v)) :
    Disjoint (Finset.univ.filter fun i ↦ u i ≠ 0) (Finset.univ.filter fun i ↦ v i ≠ 0) := by
  classical
  set su := Finset.univ.filter fun i ↦ u i ≠ 0
  set sv := Finset.univ.filter fun i ↦ v i ≠ 0
  have hsub : (Finset.univ.filter fun i ↦ (u + v) i ≠ 0) ⊆ (su ∪ sv) \ (su ∩ sv) := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Pi.add_apply] at hi
    rw [Finset.mem_sdiff, Finset.mem_union, Finset.mem_inter]
    rcases zmod2_eq_zero_or_one (u i) with hu | hu <;>
      rcases zmod2_eq_zero_or_one (v i) with hv | hv <;>
        simp_all [su, sv, CharTwo.add_self_eq_zero]
  have hcard : hammingNorm (u + v) ≤ (su ∪ sv).card - (su ∩ sv).card := by
    have h1 := Finset.card_le_card hsub
    rwa [Finset.card_sdiff_of_subset (Finset.inter_subset_union)] at h1
  have hu_card : su.card = k := hu
  have hv_card : sv.card = k := hv
  have hunion := Finset.card_union_add_card_inter su sv
  have hinter0 : (su ∩ sv).card = 0 := by omega
  exact Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp hinter0)

private theorem card_le_div_of_pairwise_disjoint {α : Type*} {n k : ℕ} (_hk : 0 < k)
    (s : Finset α) (f : α → Finset (Fin n)) (hcard : ∀ a ∈ s, (f a).card = k)
    (hdisj : (s : Set α).PairwiseDisjoint f) :
    s.card * k ≤ n := by
  classical
  have hbi : (s.biUnion f).card = ∑ a ∈ s, (f a).card := Finset.card_biUnion hdisj
  have hsum : ∑ a ∈ s, (f a).card = s.card * k := by
    rw [Finset.sum_congr rfl hcard, Finset.sum_const, smul_eq_mul]
  have hle : (s.biUnion f).card ≤ n := by
    simpa [Fintype.card_fin] using Finset.card_le_univ (s.biUnion f)
  omega

/-- The extended binary Golay code has covering radius at most `4`: every binary vector of length
`24` lies at Hamming distance at most `4` from some Golay codeword. -/
public theorem exists_hammingDist_le_four (u : Fin 24 → ZMod 2) :
    ∃ d ∈ BinaryGolay.code, hammingDist u d ≤ 4 := by
  classical
  let Q := (Fin 24 → ZMod 2) ⧸ BinaryGolay.code
  let π : (Fin 24 → ZMod 2) →ₗ[ZMod 2] Q := BinaryGolay.code.mkQ
  have hcardQ : Fintype.card Q = 4096 := by
    have hmul : Fintype.card BinaryGolay.code * Fintype.card Q =
        Fintype.card (Fin 24 → ZMod 2) := by
      have h := Submodule.card_eq_card_quotient_mul_card (BinaryGolay.code : Submodule (ZMod 2) _)
      simp only [Nat.card_eq_fintype_card] at h
      linarith
    have hcode : Fintype.card BinaryGolay.code = 4096 := by
      rw [← Nat.card_eq_fintype_card, BinaryGolay.natCard_code]
    have hall : Fintype.card (Fin 24 → ZMod 2) = 16777216 := by
      simp [Fintype.card_pi, ZMod.card]
    rw [hcode, hall] at hmul; omega
  let S3 : Finset (Fin 24 → ZMod 2) := Finset.univ.filter fun v ↦ hammingNorm v ≤ 3
  let S4 : Finset (Fin 24 → ZMod 2) := Finset.univ.filter fun v ↦ hammingNorm v = 4
  have hS3_inj : Set.InjOn π S3 := by
    intro a ha b hb hab
    simp only [S3, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    have hmem : a - b ∈ BinaryGolay.code := (Submodule.Quotient.eq _).mp hab
    by_contra hne
    have hne0 : a - b ≠ 0 := sub_ne_zero.mpr hne
    have h8 : 8 ≤ hammingNorm (a - b) := BinaryGolay.eight_le_hammingNorm hmem hne0
    have htri : hammingNorm (a - b) ≤ hammingNorm a + hammingNorm b := by
      exact hammingNorm_sub_le_add a b
    omega
  have hS3_card : S3.card = 2325 := by
    have hsplit : S3 = (Finset.univ.filter fun v : Fin 24 → ZMod 2 ↦ hammingNorm v = 0) ∪
        ((Finset.univ.filter fun v : Fin 24 → ZMod 2 ↦ hammingNorm v = 1) ∪
        ((Finset.univ.filter fun v : Fin 24 → ZMod 2 ↦ hammingNorm v = 2) ∪
        (Finset.univ.filter fun v : Fin 24 → ZMod 2 ↦ hammingNorm v = 3))) := by
      ext v
      simp only [S3, Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and]
      omega
    rw [hsplit]
    rw [Finset.card_union_of_disjoint, Finset.card_union_of_disjoint, Finset.card_union_of_disjoint]
    · simp only [card_filter_hammingNorm_eq]
      decide
    · rw [Finset.disjoint_left]; intro v h1 h2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
    · rw [Finset.disjoint_left]; intro v h1 h2
      simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and] at h1 h2; omega
    · rw [Finset.disjoint_left]; intro v h1 h2
      simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and] at h1 h2; omega
  have hS4_card : S4.card = 10626 := by
    rw [show S4.card = Nat.choose 24 4 from card_filter_hammingNorm_eq 4]
    decide
  have hdisj_img : Disjoint (S3.image π) (S4.image π) := by
    rw [Finset.disjoint_left]
    intro q hq3 hq4
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hq3
    obtain ⟨b, hb, hab⟩ := Finset.mem_image.mp hq4
    simp only [S3, S4, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    have hmem : a - b ∈ BinaryGolay.code := (Submodule.Quotient.eq _).mp hab.symm
    have hne : a - b ≠ 0 := by
      intro h0; have := sub_eq_zero.mp h0; subst this; omega
    have h8 : 8 ≤ hammingNorm (a - b) := BinaryGolay.eight_le_hammingNorm hmem hne
    have htri : hammingNorm (a - b) ≤ hammingNorm a + hammingNorm b := by
      exact hammingNorm_sub_le_add a b
    omega
  have hfiber : ∀ q ∈ S4.image π, (S4.filter fun v ↦ π v = q).card ≤ 6 := by
    intro q _
    set F := S4.filter fun v ↦ π v = q
    have hmul := card_le_div_of_pairwise_disjoint (n := 24) (k := 4) (by norm_num) F
      (fun v ↦ Finset.univ.filter fun i ↦ v i ≠ 0)
      (fun v hv ↦ (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).2)
      (fun a ha b hb hne ↦ by
        simp only [F, S4, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
        have hmem : a + b ∈ BinaryGolay.code := by
          have hs : a - b ∈ BinaryGolay.code := (Submodule.Quotient.eq _).mp (ha.2.trans hb.2.symm)
          rwa [zmod2_vec_sub_eq_add] at hs
        have hne0 : a + b ≠ 0 := by
          intro h0
          apply hne
          have : a - b = 0 := by rwa [zmod2_vec_sub_eq_add]
          exact sub_eq_zero.mp this
        exact disjoint_supp_of_hammingNorm_add_ge ha.1 hb.1
          (BinaryGolay.eight_le_hammingNorm hmem hne0))
    omega
  have hS4_img : 1771 ≤ (S4.image π).card := by
    have hle : S4.card ≤ (S4.image π).card * 6 := by
      have h := Finset.card_le_mul_card_image S4 6 hfiber
      linarith
    omega
  have hunion_card : ((S3 ∪ S4).image π).card = Fintype.card Q := by
    apply le_antisymm (Finset.card_le_univ _)
    rw [Finset.image_union, Finset.card_union_of_disjoint hdisj_img,
      Finset.card_image_of_injOn hS3_inj, hS3_card, hcardQ]
    omega
  have hsurj : (S3 ∪ S4).image π = Finset.univ := Finset.eq_univ_of_card _ hunion_card
  have hu_mem : π u ∈ (S3 ∪ S4).image π := by rw [hsurj]; exact Finset.mem_univ _
  obtain ⟨v, hv, hvu⟩ := Finset.mem_image.mp hu_mem
  have hdiff : u - v ∈ BinaryGolay.code := (Submodule.Quotient.eq _).mp hvu.symm
  refine ⟨u - v, hdiff, ?_⟩
  rw [hammingDist_eq_hammingNorm, show -u + (u - v) = -v by abel, hammingNorm_neg]
  simp only [S3, S4, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hv
  omega

/-- Restricting the Golay code to the `16` coordinates outside any octad `O` gives a code of
covering radius at most `2`. -/
public theorem exists_hammingDist_compl_octad_le_two {O : Fin 24 → ZMod 2}
    (hO : O ∈ BinaryGolay.code) (hw : hammingNorm O = 8) (u : Fin 24 → ZMod 2) :
    ∃ d ∈ BinaryGolay.code, (Finset.univ.filter fun i ↦ O i = 0 ∧ u i ≠ d i).card ≤ 2 := by
  classical
  let sOc : Finset (Fin 24) := Finset.univ.filter fun i ↦ O i = 0
  have hcard_Oc : sOc.card = 16 := by
    have h1 : (Finset.univ.filter fun i : Fin 24 ↦ ¬O i = 0).card = 8 := hw
    have h2 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin 24)))
      (p := fun i ↦ O i = 0)
    simp only [Finset.card_univ, Fintype.card_fin] at h2
    change sOc.card + (Finset.univ.filter fun i : Fin 24 ↦ ¬O i = 0).card = 24 at h2
    omega
  let eOc : Fin 16 ≃ sOc := (Fintype.equivFinOfCardEq (by simp [hcard_Oc])).symm
  let proj : (Fin 24 → ZMod 2) →ₗ[ZMod 2] (Fin 16 → ZMod 2) :=
    { toFun := fun v j ↦ v (eOc j).1
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let C : Submodule (ZMod 2) (Fin 16 → ZMod 2) := BinaryGolay.code.map proj
  have hker : ∀ d ∈ BinaryGolay.code, proj d = 0 → d = 0 ∨ d = O := by
    intro d hd hpd
    by_cases hd0 : d = 0
    · exact Or.inl hd0
    · right
      have hsub : (Finset.univ.filter fun i ↦ d i ≠ 0) ⊆ Finset.univ.filter fun i ↦ O i ≠ 0 := by
        intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        intro hO0
        have hiOc : i ∈ sOc := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hO0⟩
        have h0 := congrFun hpd (eOc.symm ⟨i, hiOc⟩)
        simp only [proj, LinearMap.coe_mk, AddHom.coe_mk, Equiv.apply_symm_apply,
          Pi.zero_apply] at h0
        exact hi h0
      have hge8 : 8 ≤ (Finset.univ.filter fun i ↦ d i ≠ 0).card :=
        BinaryGolay.eight_le_hammingNorm hd hd0
      have hO8 : (Finset.univ.filter fun i ↦ O i ≠ 0).card = 8 := hw
      have heq_set : (Finset.univ.filter fun i ↦ d i ≠ 0) =
          Finset.univ.filter fun i ↦ O i ≠ 0 :=
        Finset.eq_of_subset_of_card_le hsub (by omega)
      ext i
      have hi : (d i ≠ 0) ↔ (O i ≠ 0) := by
        simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using
          Finset.ext_iff.mp heq_set i
      rcases zmod2_eq_zero_or_one (d i) with h1 | h1 <;>
        rcases zmod2_eq_zero_or_one (O i) with h2 | h2 <;> simp_all
  have hminC : ∀ w ∈ C, w ≠ 0 → 4 ≤ hammingNorm w := by
    rintro w hwC hw0
    obtain ⟨d, hd, rfl⟩ := Submodule.mem_map.mp hwC
    have hd0 : d ≠ 0 := fun h ↦ hw0 (by rw [h, map_zero])
    have hdO : d ≠ O := by
      rintro rfl
      apply hw0
      ext j
      exact (Finset.mem_filter.mp (eOc j).2).2
    have h8a : 8 ≤ hammingNorm d := BinaryGolay.eight_le_hammingNorm hd hd0
    have h8b : 8 ≤ hammingNorm (d + O) :=
      BinaryGolay.eight_le_hammingNorm (BinaryGolay.code.add_mem hd hO) (by
        intro h
        apply hdO
        have : d - O = 0 := by rwa [zmod2_vec_sub_eq_add]
        exact sub_eq_zero.mp this)
    have hproj_eq : hammingNorm (proj d) =
        (Finset.univ.filter fun i ↦ O i = 0 ∧ d i ≠ 0).card := by
      refine Finset.card_bij (fun j _ ↦ (eOc j).1) ?_ ?_ ?_
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        exact ⟨(Finset.mem_filter.mp (eOc j).2).2, hj⟩
      · intro j₁ _ j₂ _ h
        exact eOc.injective (Subtype.ext h)
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        refine ⟨eOc.symm ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi.1⟩⟩, ?_, ?_⟩
        · simp [proj, hi.2]
        · simp
    have hsplit_d : hammingNorm d =
        (Finset.univ.filter fun i ↦ O i = 0 ∧ d i ≠ 0).card +
        (Finset.univ.filter fun i ↦ O i ≠ 0 ∧ d i ≠ 0).card := by
      rw [hammingNorm_eq_card_filter,
        ← Finset.card_filter_add_card_filter_not (p := fun i ↦ O i = 0)]
      simp only [Finset.filter_filter, ne_eq, and_comm]
    have hsplit_dO : hammingNorm (d + O) =
        (Finset.univ.filter fun i ↦ O i = 0 ∧ d i ≠ 0).card +
        (Finset.univ.filter fun i ↦ O i ≠ 0 ∧ d i = 0).card := by
      have h1 : (Finset.univ.filter fun i ↦ (d + O) i ≠ 0) =
          (Finset.univ.filter fun i ↦ O i = 0 ∧ d i ≠ 0) ∪
          (Finset.univ.filter fun i ↦ O i ≠ 0 ∧ d i = 0) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and, Pi.add_apply]
        rcases zmod2_eq_zero_or_one (O i) with h1 | h1 <;>
          rcases zmod2_eq_zero_or_one (d i) with h2 | h2 <;> simp [h1, h2, CharTwo.add_self_eq_zero]
      rw [hammingNorm_eq_card_filter, h1, Finset.card_union_of_disjoint]
      rw [Finset.disjoint_left]
      intro i ha hb
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
      exact hb.1 ha.1
    have hOsum : (Finset.univ.filter fun i ↦ O i ≠ 0 ∧ d i ≠ 0).card +
        (Finset.univ.filter fun i ↦ O i ≠ 0 ∧ d i = 0).card = 8 := by
      have h := Finset.card_filter_add_card_filter_not
        (s := Finset.univ.filter fun i : Fin 24 ↦ O i ≠ 0) (p := fun i ↦ d i = 0)
      simp only [Finset.filter_filter] at h
      have hw' : (Finset.univ.filter fun i : Fin 24 ↦ O i ≠ 0).card = 8 := hw
      change (Finset.univ.filter fun i ↦ O i ≠ 0 ∧ d i = 0).card +
        (Finset.univ.filter fun i ↦ O i ≠ 0 ∧ d i ≠ 0).card = _ at h
      omega
    omega
  have hcardC : Fintype.card C = 2048 := by
    let p : BinaryGolay.code →ₗ[ZMod 2] C :=
      LinearMap.codRestrict C (proj.comp BinaryGolay.code.subtype) fun x ↦
        Submodule.mem_map_of_mem x.2
    have hsurj : Function.Surjective p := by
      rintro ⟨w, hw⟩
      obtain ⟨d, hd, rfl⟩ := Submodule.mem_map.mp hw
      exact ⟨⟨d, hd⟩, rfl⟩
    have hker_card : Fintype.card (LinearMap.ker p) = 2 := by
      have hset : (Finset.univ.filter fun x : BinaryGolay.code ↦ p x = 0) =
          {⟨0, BinaryGolay.code.zero_mem⟩, ⟨O, hO⟩} := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        constructor
        · intro hx
          have h0 : proj x.1 = 0 := congrArg Subtype.val hx
          rcases hker x.1 x.2 h0 with h | h
          · exact Or.inl (Subtype.ext h)
          · exact Or.inr (Subtype.ext h)
        · rintro (rfl | rfl)
          · exact Subtype.ext (funext fun j ↦ by change proj 0 j = 0; simp [proj])
          · exact Subtype.ext (funext fun j ↦ by
              change proj O j = 0; simp [proj, (Finset.mem_filter.mp (eOc j).2).2])
      have hO_ne0 : O ≠ 0 := by intro h0; rw [h0, hammingNorm_zero] at hw; omega
      have hcard_f : (Finset.univ.filter fun x : BinaryGolay.code ↦ p x = 0).card = 2 := by
        rw [hset, Finset.card_pair]
        intro heq
        exact hO_ne0 (congrArg Subtype.val heq).symm
      trans (Finset.univ.filter fun x : BinaryGolay.code ↦ p x = 0).card
      · exact Fintype.card_of_subtype _ fun x ↦ by simp [LinearMap.mem_ker]
      · exact hcard_f
    have hmul : Fintype.card (LinearMap.ker p) * Fintype.card C =
        Fintype.card BinaryGolay.code := by
      have heq := Fintype.card_congr (LinearMap.quotKerEquivOfSurjective p hsurj).toEquiv
      have h2 := Submodule.card_eq_card_quotient_mul_card (LinearMap.ker p)
      simp only [Nat.card_eq_fintype_card] at h2
      rw [heq] at h2
      linarith
    have hcode : Fintype.card BinaryGolay.code = 4096 := by
      rw [← Nat.card_eq_fintype_card, BinaryGolay.natCard_code]
    rw [hker_card, hcode] at hmul; omega
  let Q := (Fin 16 → ZMod 2) ⧸ C
  let π : (Fin 16 → ZMod 2) →ₗ[ZMod 2] Q := C.mkQ
  have hcardQ : Fintype.card Q = 32 := by
    have hmul : Fintype.card C * Fintype.card Q = Fintype.card (Fin 16 → ZMod 2) := by
      have h := Submodule.card_eq_card_quotient_mul_card C
      simp only [Nat.card_eq_fintype_card] at h
      linarith
    have hall : Fintype.card (Fin 16 → ZMod 2) = 65536 := by
      simp [Fintype.card_pi, ZMod.card]
    rw [hcardC, hall] at hmul; omega
  let S1 : Finset (Fin 16 → ZMod 2) := Finset.univ.filter fun v ↦ hammingNorm v ≤ 1
  let S2 : Finset (Fin 16 → ZMod 2) := Finset.univ.filter fun v ↦ hammingNorm v = 2
  have hS1_inj : Set.InjOn π S1 := by
    intro a ha b hb hab
    simp only [S1, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    have hmem : a - b ∈ C := (Submodule.Quotient.eq _).mp hab
    by_contra hne
    have h4 : 4 ≤ hammingNorm (a - b) := hminC _ hmem (sub_ne_zero.mpr hne)
    have htri : hammingNorm (a - b) ≤ hammingNorm a + hammingNorm b := by
      exact hammingNorm_sub_le_add a b
    omega
  have hS1_card : S1.card = 17 := by
    have hsplit : S1 = (Finset.univ.filter fun v : Fin 16 → ZMod 2 ↦ hammingNorm v = 0) ∪
        (Finset.univ.filter fun v : Fin 16 → ZMod 2 ↦ hammingNorm v = 1) := by
      ext v; simp only [S1, Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and]; omega
    rw [hsplit, Finset.card_union_of_disjoint]
    · simp only [card_filter_hammingNorm_eq]; decide
    · rw [Finset.disjoint_left]; intro v h1 h2;
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
  have hS2_card : S2.card = 120 := by
    rw [show S2.card = Nat.choose 16 2 from card_filter_hammingNorm_eq 2]; decide
  have hdisj_img : Disjoint (S1.image π) (S2.image π) := by
    rw [Finset.disjoint_left]
    intro q hq1 hq2
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hq1
    obtain ⟨b, hb, hab⟩ := Finset.mem_image.mp hq2
    simp only [S1, S2, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    have hmem : a - b ∈ C := (Submodule.Quotient.eq _).mp hab.symm
    have hne : a - b ≠ 0 := by intro h0; have := sub_eq_zero.mp h0; subst this; omega
    have h4 : 4 ≤ hammingNorm (a - b) := hminC _ hmem hne
    have htri : hammingNorm (a - b) ≤ hammingNorm a + hammingNorm b := by
      exact hammingNorm_sub_le_add a b
    omega
  have hfiber : ∀ q ∈ S2.image π, (S2.filter fun v ↦ π v = q).card ≤ 8 := by
    intro q _
    set F := S2.filter fun v ↦ π v = q
    have hmul := card_le_div_of_pairwise_disjoint (n := 16) (k := 2) (by norm_num) F
      (fun v ↦ Finset.univ.filter fun i ↦ v i ≠ 0)
      (fun v hv ↦ (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).2)
      (fun a ha b hb hne ↦ by
        simp only [F, S2, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
        have hmem : a + b ∈ C := by
          have hs : a - b ∈ C := (Submodule.Quotient.eq _).mp (ha.2.trans hb.2.symm)
          rwa [zmod2_vec_sub_eq_add] at hs
        have hne0 : a + b ≠ 0 := by
          intro h0; apply hne
          have : a - b = 0 := by rwa [zmod2_vec_sub_eq_add]
          exact sub_eq_zero.mp this
        exact disjoint_supp_of_hammingNorm_add_ge ha.1 hb.1 (hminC _ hmem hne0))
    omega
  have hS2_img : 15 ≤ (S2.image π).card := by
    have hle := Finset.card_le_mul_card_image S2 8 hfiber
    omega
  have hsurj : (S1 ∪ S2).image π = Finset.univ := by
    apply Finset.eq_univ_of_card
    apply le_antisymm (Finset.card_le_univ _)
    rw [Finset.image_union, Finset.card_union_of_disjoint hdisj_img,
      Finset.card_image_of_injOn hS1_inj, hS1_card, hcardQ]
    omega
  have hu_mem : π (proj u) ∈ (S1 ∪ S2).image π := by rw [hsurj]; exact Finset.mem_univ _
  obtain ⟨v, hv, hvu⟩ := Finset.mem_image.mp hu_mem
  have hdiff : proj u - v ∈ C := (Submodule.Quotient.eq _).mp hvu.symm
  obtain ⟨d, hd, hpd⟩ := Submodule.mem_map.mp hdiff
  refine ⟨d, hd, ?_⟩
  have hcard_eq : (Finset.univ.filter fun i ↦ O i = 0 ∧ u i ≠ d i).card = hammingNorm v := by
    refine Finset.card_bij (fun i hi ↦ eOc.symm ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (Finset.mem_filter.mp hi).2.1⟩⟩) ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      have h := congrFun hpd (eOc.symm ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi.1⟩⟩)
      simp only [proj, LinearMap.coe_mk, AddHom.coe_mk, Pi.sub_apply, Equiv.apply_symm_apply] at h
      intro hv0
      rw [hv0, sub_zero] at h
      exact hi.2 h.symm
    · intro i₁ hi₁ i₂ hi₂ heq
      exact congrArg Subtype.val (eOc.symm.injective heq)
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      have h := congrFun hpd j
      simp only [proj, LinearMap.coe_mk, AddHom.coe_mk, Pi.sub_apply] at h
      refine ⟨(eOc j).1, ?_, by simp⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨(Finset.mem_filter.mp (eOc j).2).2, fun heq ↦ hj ?_⟩
      rw [heq] at h
      have : -v j = 0 := by simpa [sub_self] using h.symm
      exact neg_eq_zero.mp this
  rw [hcard_eq]
  simp only [S1, S2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hv
  omega

/-- Restricting the Golay code to the `12` coordinates outside any dodecad `D` yields the full
even-weight hyperplane: every vector with evenly many `1`s outside `D` agrees outside `D` with
some Golay codeword. -/
public theorem exists_eq_on_compl_dodecad {D : Fin 24 → ZMod 2}
    (hD : D ∈ BinaryGolay.code) (hw : hammingNorm D = 12) (u : Fin 24 → ZMod 2)
    (heven : Even (Finset.univ.filter fun i ↦ D i = 0 ∧ u i = 1).card) :
    ∃ d ∈ BinaryGolay.code, ∀ i, D i = 0 → d i = u i := by
  classical
  let sDc : Finset (Fin 24) := Finset.univ.filter fun i ↦ D i = 0
  have hcard_Dc : sDc.card = 12 := by
    have h1 : (Finset.univ.filter fun i : Fin 24 ↦ ¬D i = 0).card = 12 := hw
    have h2 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin 24)))
      (p := fun i ↦ D i = 0)
    simp only [Finset.card_univ, Fintype.card_fin] at h2
    change sDc.card + (Finset.univ.filter fun i : Fin 24 ↦ ¬D i = 0).card = 24 at h2
    omega
  let eDc : Fin 12 ≃ sDc := (Fintype.equivFinOfCardEq (by simp [hcard_Dc])).symm
  let proj : (Fin 24 → ZMod 2) →ₗ[ZMod 2] (Fin 12 → ZMod 2) :=
    { toFun := fun v j ↦ v (eDc j).1
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let C : Submodule (ZMod 2) (Fin 12 → ZMod 2) := BinaryGolay.code.map proj
  let φ : (Fin 12 → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
    { toFun := fun w ↦ ∑ j : Fin 12, w j
      map_add' := fun _ _ ↦ Finset.sum_add_distrib
      map_smul' := fun a w ↦ by simp [Finset.mul_sum] }
  let H : Submodule (ZMod 2) (Fin 12 → ZMod 2) := LinearMap.ker φ
  have hker : ∀ d ∈ BinaryGolay.code, proj d = 0 → d = 0 ∨ d = D := by
    intro d hd hpd
    by_cases hd0 : d = 0
    · exact Or.inl hd0
    · right
      have hsub : (Finset.univ.filter fun i ↦ d i ≠ 0) ⊆ Finset.univ.filter fun i ↦ D i ≠ 0 := by
        intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        intro hD0
        have hiDc : i ∈ sDc := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hD0⟩
        have h0 := congrFun hpd (eDc.symm ⟨i, hiDc⟩)
        simp only [proj, LinearMap.coe_mk, AddHom.coe_mk, Equiv.apply_symm_apply,
          Pi.zero_apply] at h0
        exact hi h0
      have hle12 : hammingNorm d ≤ 12 := (Finset.card_le_card hsub).trans hw.le
      have hne8 : hammingNorm d ≠ 8 := by
        intro h8
        have hmem_add : d + D ∈ BinaryGolay.code := BinaryGolay.code.add_mem hd hD
        have hne_add : d + D ≠ 0 := by
          intro h0
          have : d = D := by
            have hs : d - D = 0 := by rwa [zmod2_vec_sub_eq_add]
            exact sub_eq_zero.mp hs
          rw [this] at h8
          omega
        have hge8 : 8 ≤ hammingNorm (d + D) := BinaryGolay.eight_le_hammingNorm hmem_add hne_add
        have hset : (Finset.univ.filter fun i ↦ (d + D) i ≠ 0) =
            (Finset.univ.filter fun i ↦ D i ≠ 0) \ (Finset.univ.filter fun i ↦ d i ≠ 0) := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and, Pi.add_apply]
          by_cases hdi : d i = 0
          · simp [hdi]
          · have hDi : D i ≠ 0 := (Finset.mem_filter.mp (hsub (Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, hdi⟩))).2
            have hd1 : d i = 1 := (zmod2_ne_zero_iff _).mp hdi
            have hD1 : D i = 1 := (zmod2_ne_zero_iff _).mp hDi
            simp [hd1, hD1, CharTwo.add_self_eq_zero]
        have hcard4 : hammingNorm (d + D) = 4 := by
          rw [hammingNorm_eq_card_filter, hset, Finset.card_sdiff_of_subset hsub]
          have hd8 : (Finset.univ.filter fun i ↦ d i ≠ 0).card = 8 := h8
          have hD12 : (Finset.univ.filter fun i ↦ D i ≠ 0).card = 12 := hw
          omega
        omega
      have hmem_wt := BinaryGolay.hammingNorm_mem hd
      have h12 : hammingNorm d = 12 := by
        have hge8 : 8 ≤ hammingNorm d := BinaryGolay.eight_le_hammingNorm hd hd0
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem_wt
        omega
      have hD12 : (Finset.univ.filter fun i ↦ D i ≠ 0).card = 12 := hw
      have hd12 : (Finset.univ.filter fun i ↦ d i ≠ 0).card = 12 := h12
      have heq_set : (Finset.univ.filter fun i ↦ d i ≠ 0) =
          Finset.univ.filter fun i ↦ D i ≠ 0 :=
        Finset.eq_of_subset_of_card_le hsub (by omega)
      ext i
      have hi : (d i ≠ 0) ↔ (D i ≠ 0) := by
        simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using
          Finset.ext_iff.mp heq_set i
      rcases zmod2_eq_zero_or_one (d i) with h1 | h1 <;>
        rcases zmod2_eq_zero_or_one (D i) with h2 | h2 <;> simp_all
  have hC_le_H : C ≤ H := by
    rintro _ ⟨d, hd, rfl⟩
    change ∑ j : Fin 12, d (eDc j).1 = 0
    have hsum_Dc : ∑ j : Fin 12, d (eDc j).1 = ∑ i ∈ sDc, d i := by
      rw [← Finset.sum_coe_sort sDc]
      exact Equiv.sum_comp eDc (fun x : sDc ↦ d x.1)
    rw [hsum_Dc]
    have htot : ∑ i : Fin 24, d i = 0 := by
      have hev : Even (hammingNorm d) :=
        BinaryCode.isEven_iff.mp BinaryGolay.isDoublyEven_code.isEven d hd
      have hsum : ∑ i : Fin 24, d i = (hammingNorm d : ZMod 2) := by
        rw [hammingNorm, Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rcases zmod2_eq_zero_or_one (d i) with h | h <;> simp [h]
      rw [hsum]; rcases hev with ⟨k, hk⟩; rw [hk]; simp [CharTwo.add_self_eq_zero]
    have horth : ∑ i : Fin 24, d i * D i = 0 := by
      have hdual : d ∈ BinaryGolay.code.euclideanDual := by
        rwa [BinaryGolay.euclideanDual_code]
      have hdot : D ⬝ᵥ d = 0 := (Submodule.mem_euclideanDual.mp hdual) D hD
      simpa only [dotProduct, mul_comm] using hdot
    have hsplit : ∑ i : Fin 24, d i = (∑ i ∈ sDc, d i) + ∑ i ∈ sDcᶜ, d i := by
      rw [Finset.sum_add_sum_compl]
    have hcomp : ∑ i ∈ sDcᶜ, d i = ∑ i : Fin 24, d i * D i := by
      have hfilter : sDcᶜ = Finset.univ.filter fun i : Fin 24 ↦ D i ≠ 0 := by
        ext i; simp [sDc]
      rw [hfilter, Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rcases zmod2_eq_zero_or_one (D i) with h | h <;> simp [h]
    rw [hcomp, horth, add_zero] at hsplit
    exact hsplit.symm.trans htot
  have hcardC : Fintype.card C = 2048 := by
    let p : BinaryGolay.code →ₗ[ZMod 2] C :=
      LinearMap.codRestrict C (proj.comp BinaryGolay.code.subtype) fun x ↦
        Submodule.mem_map_of_mem x.2
    have hsurj : Function.Surjective p := by
      rintro ⟨w, hw⟩
      obtain ⟨d, hd, rfl⟩ := Submodule.mem_map.mp hw
      exact ⟨⟨d, hd⟩, rfl⟩
    have hker_card : Fintype.card (LinearMap.ker p) = 2 := by
      have hset : (Finset.univ.filter fun x : BinaryGolay.code ↦ p x = 0) =
          {⟨0, BinaryGolay.code.zero_mem⟩, ⟨D, hD⟩} := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        constructor
        · intro hx
          have h0 : proj x.1 = 0 := congrArg Subtype.val hx
          rcases hker x.1 x.2 h0 with h | h
          · exact Or.inl (Subtype.ext h)
          · exact Or.inr (Subtype.ext h)
        · rintro (rfl | rfl)
          · exact Subtype.ext (funext fun j ↦ by change proj 0 j = 0; simp [proj])
          · exact Subtype.ext (funext fun j ↦ by
              change proj D j = 0; simp [proj, (Finset.mem_filter.mp (eDc j).2).2])
      have hD_ne0 : D ≠ 0 := by intro h0; rw [h0, hammingNorm_zero] at hw; omega
      have hcard_f : (Finset.univ.filter fun x : BinaryGolay.code ↦ p x = 0).card = 2 := by
        rw [hset, Finset.card_pair]
        intro heq; exact hD_ne0 (congrArg Subtype.val heq).symm
      trans (Finset.univ.filter fun x : BinaryGolay.code ↦ p x = 0).card
      · exact Fintype.card_of_subtype _ fun x ↦ by simp [LinearMap.mem_ker]
      · exact hcard_f
    have hmul : Fintype.card (LinearMap.ker p) * Fintype.card C =
        Fintype.card BinaryGolay.code := by
      have heq := Fintype.card_congr (LinearMap.quotKerEquivOfSurjective p hsurj).toEquiv
      have h2 := Submodule.card_eq_card_quotient_mul_card (LinearMap.ker p)
      simp only [Nat.card_eq_fintype_card] at h2
      rw [heq] at h2; linarith
    have hcode : Fintype.card BinaryGolay.code = 4096 := by
      rw [← Nat.card_eq_fintype_card, BinaryGolay.natCard_code]
    rw [hker_card, hcode] at hmul; omega
  have hcardH : Fintype.card H = 2048 := by
    let φ : (Fin 12 → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
      { toFun := fun w ↦ ∑ j : Fin 12, w j
        map_add' := fun _ _ ↦ Finset.sum_add_distrib
        map_smul' := fun a w ↦ by simp [Finset.mul_sum] }
    have hsurj : Function.Surjective φ := fun z ↦
      ⟨Pi.single 0 z, by simp [φ]⟩
    have hmul : Fintype.card H * Fintype.card (ZMod 2) = Fintype.card (Fin 12 → ZMod 2) := by
      have heq := Fintype.card_congr (LinearMap.quotKerEquivOfSurjective φ hsurj).toEquiv
      have h2 := Submodule.card_eq_card_quotient_mul_card (LinearMap.ker φ)
      simp only [Nat.card_eq_fintype_card] at h2
      rw [heq] at h2
      change Fintype.card (LinearMap.ker φ) * Fintype.card (ZMod 2) = _
      linarith
    have hall : Fintype.card (Fin 12 → ZMod 2) = 4096 := by simp [Fintype.card_pi, ZMod.card]
    have h2 : Fintype.card (ZMod 2) = 2 := ZMod.card 2
    rw [h2, hall] at hmul; omega
  have hC_eq_H : C = H := by
    apply Submodule.eq_of_le_of_finrank_eq hC_le_H
    have h1 := Module.natCard_eq_pow_finrank (K := ZMod 2) (V := C)
    have h2 := Module.natCard_eq_pow_finrank (K := ZMod 2) (V := H)
    rw [Nat.card_eq_fintype_card, hcardC] at h1
    rw [Nat.card_eq_fintype_card, hcardH] at h2
    have hcardZ : Nat.card (ZMod 2) = 2 := by rw [Nat.card_eq_fintype_card, ZMod.card]
    rw [hcardZ] at h1 h2
    exact Nat.pow_right_injective (by norm_num) (h1.symm.trans h2)
  have huH : proj u ∈ H := by
    change ∑ j : Fin 12, u (eDc j).1 = 0
    have hsum_Dc : ∑ j : Fin 12, u (eDc j).1 = ∑ i ∈ sDc, u i := by
      rw [← Finset.sum_coe_sort sDc]
      exact Equiv.sum_comp eDc (fun x : sDc ↦ u x.1)
    rw [hsum_Dc]
    have hcard_sum : ∑ i ∈ sDc, u i =
        ((Finset.univ.filter fun i ↦ D i = 0 ∧ u i = 1).card : ZMod 2) := by
      have h1 : (Finset.univ.filter fun i ↦ D i = 0 ∧ u i = 1) =
          sDc.filter fun i ↦ u i = 1 := by ext i; simp [sDc]
      rw [h1, Finset.card_eq_sum_ones]
      conv_rhs => rw [Finset.sum_filter]
      rw [Nat.cast_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rcases zmod2_eq_zero_or_one (u i) with h | h <;> simp [h]
    rw [hcard_sum]
    rcases heven with ⟨k, hk⟩
    rw [hk]
    simp [CharTwo.add_self_eq_zero]
  rw [← hC_eq_H] at huH
  obtain ⟨d, hd, hpd⟩ := Submodule.mem_map.mp huH
  refine ⟨d, hd, fun i hi ↦ ?_⟩
  have h := congrFun hpd (eDc.symm ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩)
  simpa [proj] using h

/-! ## Mod-`2` coset norm bound `‖z - 2 x‖² ≤ 8` -/

private theorem leechLattice_form_intCast (a : Fin 24 → ℤ) :
    leechLattice.form (fun i ↦ (a i : ℚ)) (fun i ↦ (a i : ℚ)) =
      ((∑ i, a i ^ 2 : ℤ) : ℚ) / 2 := by
  have h := leechLattice_norm_intCast_div_two (fun i ↦ 2 * a i)
  have h1 : (fun i : Fin 24 ↦ ((2 * a i : ℤ) : ℚ) / 2) = fun i ↦ (a i : ℚ) := by
    ext i; push_cast; ring
  rw [IntegralLattice.norm_apply, h1] at h
  rw [h]
  have h2 : ∑ i : Fin 24, (2 * a i) ^ 2 = 4 * ∑ i : Fin 24, a i ^ 2 := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
  rw [h2]; push_cast; ring

private theorem leechLattice_form_intCast_div_two (a : Fin 24 → ℤ) :
    leechLattice.form (fun i ↦ (a i : ℚ) / 2) (fun i ↦ (a i : ℚ) / 2) =
      ((∑ i, a i ^ 2 : ℤ) : ℚ) / 8 := by
  simpa only [IntegralLattice.norm_apply] using leechLattice_norm_intCast_div_two a

/-- Helper for `z ∈ s + K`: every odd-coset Leech vector lies within squared distance `8` of
`2 Λ`. -/
private theorem exists_norm_sub_two_smul_le_eight_odd {b : Fin 24 → ℤ}
    (hb : (fun i ↦ (b i : ZMod 2)) ∈ BinaryGolay.code)
    (hsum : ∑ i, (2 * b i + 1) ≡ 4 * 1 [ZMOD 8]) :
    ∃ x ∈ leechLattice.carrier,
      leechLattice.form ((fun i ↦ ((2 * b i + 1 : ℤ) : ℚ) / 2) - (2 : ℚ) • x)
        ((fun i ↦ ((2 * b i + 1 : ℤ) : ℚ) / 2) - (2 : ℚ) • x) ≤ 8 := by
  classical
  let a : Fin 24 → ℤ := fun i ↦ 2 * b i + 1
  let c : Fin 24 → ZMod 2 := fun i ↦ (b i : ZMod 2)
  let v : Fin 24 → ZMod 2 := fun i ↦ if a i % 8 = 3 ∨ a i % 8 = 5 then 1 else 0
  obtain ⟨d, hd, hdist⟩ := exists_hammingDist_le_four v
  let v' : Fin 24 → ZMod 2 := v + d
  have hv'_le : hammingNorm v' ≤ 4 := by rw [hammingNorm_add_eq_hammingDist]; exact hdist
  -- Base representative `y₀ i ∈ {-3, -1, 1, 3}` matching `(a i - 4 * d_val i) mod 8`.
  let y₀ : Fin 24 → ℤ := fun i ↦
    if c i = 0 then (if v' i = 0 then 1 else -3) else (if v' i = 0 then -1 else 3)
  have hy₀_mod8 : ∀ i : Fin 24, (a i - y₀ i) % 8 = 4 * (d i).val := by
    intro i
    have hci : b i % 2 = (c i).val := by
      have h := ZMod.val_intCast (n := 2) (b i)
      simpa [c] using h.symm
    have hai : a i = 2 * b i + 1 := rfl
    have hvi : (v i).val = if a i % 8 = 3 ∨ a i % 8 = 5 then 1 else 0 := by
      by_cases h : a i % 8 = 3 ∨ a i % 8 = 5 <;> simp [v, h, ZMod.val_one]
    rcases zmod2_eq_zero_or_one (c i) with hc | hc <;>
      rcases zmod2_eq_zero_or_one (v i) with hv | hv <;>
      rcases zmod2_eq_zero_or_one (d i) with hd | hd <;>
      simp only [v', y₀, Pi.add_apply, hc, hv, hd, ZMod.val_zero, ZMod.val_one,
        add_zero, zero_add, CharTwo.add_self_eq_zero, ite_true, ite_false, one_ne_zero
        ] at hci hvi ⊢ <;> split_ifs at hvi <;> omega
  have hy₀_sum_mod8 : (∑ i : Fin 24, y₀ i) % 8 = (4 * (hammingNorm v' : ℤ)) % 8 := by
    have hpt : ∀ i : Fin 24, y₀ i ≡ 1 - 2 * ((c i).val : ℤ) + 4 * ((v' i).val : ℤ) [ZMOD 8] := by
      intro i
      rcases zmod2_eq_zero_or_one (c i) with hc | hc <;>
        rcases zmod2_eq_zero_or_one (v' i) with hv | hv <;>
        simp [y₀, Int.ModEq, ZMod.val_one, hc, hv]
    have hsum_mod : ∑ i : Fin 24, y₀ i ≡
        ∑ i : Fin 24, (1 - 2 * ((c i).val : ℤ) + 4 * ((v' i).val : ℤ)) [ZMOD 8] :=
      int_modEq_sum Finset.univ fun i _ ↦ hpt i
    have hwt_c : ∑ i : Fin 24, ((c i).val : ℤ) = (hammingNorm c : ℤ) := sum_zmod2_val c
    have hwt_v' : ∑ i : Fin 24, ((v' i).val : ℤ) = (hammingNorm v' : ℤ) := sum_zmod2_val v'
    have hc4 : 4 ∣ hammingNorm c :=
      BinaryCode.isDoublyEven_iff.mp BinaryGolay.isDoublyEven_code c hb
    have hcalc : ∑ i : Fin 24, (1 - 2 * ((c i).val : ℤ) + 4 * ((v' i).val : ℤ)) =
        24 - 2 * (hammingNorm c : ℤ) + 4 * (hammingNorm v' : ℤ) := by
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, ← Finset.mul_sum,
        hwt_c, hwt_v']; ring
    rw [Int.ModEq] at hsum_mod
    rw [hsum_mod, hcalc]
    obtain ⟨q, hq⟩ := hc4
    omega
  have hv'_odd : hammingNorm v' = 1 ∨ hammingNorm v' = 3 := by
    have hdiff_mod8 : (∑ i : Fin 24, (a i - y₀ i)) % 8 = (4 * (hammingNorm d : ℤ)) % 8 := by
      have h1 : ∑ i : Fin 24, (a i - y₀ i) ≡ ∑ i : Fin 24, (4 * ((d i).val : ℤ)) [ZMOD 8] :=
        int_modEq_sum Finset.univ fun i _ ↦ by
          change (a i - y₀ i) % 8 = (4 * ((d i).val : ℤ)) % 8
          rw [hy₀_mod8 i]; have := (d i).val_lt; omega
      have hwt_d : ∑ i : Fin 24, ((d i).val : ℤ) = (hammingNorm d : ℤ) := sum_zmod2_val d
      rw [← Finset.mul_sum, hwt_d] at h1
      exact h1
    have hd4 : 4 ∣ hammingNorm d :=
      BinaryCode.isDoublyEven_iff.mp BinaryGolay.isDoublyEven_code d hd
    obtain ⟨qd, hqd⟩ := hd4
    have ha4 : (∑ i : Fin 24, a i) % 8 = 4 := by
      simpa [a, Int.ModEq] using hsum
    have hsub_sum : ∑ i : Fin 24, (a i - y₀ i) = (∑ i : Fin 24, a i) - ∑ i : Fin 24, y₀ i :=
      Finset.sum_sub_distrib _ _
    omega
  -- Pick an index `i₀` where `v' i₀ ≠ 0` (so `y₀ i₀ = ±3`).
  have hv'_pos : 0 < hammingNorm v' := by omega
  obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp hv'_pos
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi₀
  have hi₀_eq : v' i₀ = 1 := (zmod2_ne_zero_iff _).mp hi₀
  -- Define `y` by optionally shifting `y₀ i₀` by `±8` to force `16 ∣ ∑ (a - y)`.
  have hdiff_div8 : 8 ∣ ∑ i : Fin 24, (a i - y₀ i) := by
    have h1 : ∑ i : Fin 24, (a i - y₀ i) ≡ ∑ i : Fin 24, (4 * ((d i).val : ℤ)) [ZMOD 8] :=
      int_modEq_sum Finset.univ fun i _ ↦ by
          change (a i - y₀ i) % 8 = (4 * ((d i).val : ℤ)) % 8
          rw [hy₀_mod8 i]; have := (d i).val_lt; omega
    have hwt_d : ∑ i : Fin 24, ((d i).val : ℤ) = (hammingNorm d : ℤ) := sum_zmod2_val d
    rw [← Finset.mul_sum, hwt_d] at h1
    obtain ⟨qd, hqd⟩ := (BinaryCode.isDoublyEven_iff.mp BinaryGolay.isDoublyEven_code) d hd
    rw [Int.ModEq] at h1
    omega
  let delta : ℤ := if (∑ i : Fin 24, (a i - y₀ i)) % 16 = 0 then 0
    else if y₀ i₀ = 3 then -8 else 8
  let y : Fin 24 → ℤ := fun i ↦ if i = i₀ then y₀ i + delta else y₀ i
  -- Set `bx i = (a i - y i) / 4`, then `x = fun i ↦ (bx i : ℚ) ∈ K ⊂ Λ`.
  have hdiv4 : ∀ i : Fin 24, 4 ∣ a i - y i := by
    intro i
    have h8 := hy₀_mod8 i
    by_cases hi : i = i₀
    · subst hi; simp only [y, ite_true, delta]; split_ifs <;> omega
    · simp only [y, hi, ite_false]; omega
  let bx : Fin 24 → ℤ := fun i ↦ (a i - y i) / 4
  have hbx_eq : ∀ i : Fin 24, 4 * bx i = a i - y i := fun i ↦ Int.mul_ediv_cancel' (hdiv4 i)
  have hbx_mod2 : (fun i ↦ (bx i : ZMod 2)) = d := by
    ext i
    have h8 := hy₀_mod8 i
    have h4 := hbx_eq i
    have hmod : bx i % 2 = (d i).val := by
      by_cases hi : i = i₀
      · subst hi; simp only [y, ite_true, delta] at h4; split_ifs at h4 <;> omega
      · simp only [y, hi, ite_false] at h4; omega
    have hcast : (bx i : ZMod 2) = ((bx i % 2 : ℤ) : ZMod 2) := (ZMod.intCast_mod (bx i) 2).symm
    rw [hcast, hmod, Int.cast_natCast, ZMod.natCast_zmod_val]
  have hbx_sum : 4 ∣ ∑ i : Fin 24, bx i := by
    have hsum_y : ∑ i : Fin 24, (a i - y i) = (∑ i : Fin 24, (a i - y₀ i)) - delta := by
      have hpt : ∀ i : Fin 24, a i - y i = (a i - y₀ i) - (if i = i₀ then delta else 0) := by
        intro i; by_cases hi : i = i₀ <;> simp [y, hi]; ring
      simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    have h4sum : 4 * ∑ i : Fin 24, bx i = ∑ i : Fin 24, (a i - y i) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ hbx_eq i
    have h16 : 16 ∣ ∑ i : Fin 24, (a i - y i) := by
      rw [hsum_y]
      obtain ⟨k, hk⟩ := hdiff_div8
      simp only [delta]
      split_ifs <;> omega
    omega
  have hx_mem : (fun i ↦ (bx i : ℚ)) ∈ leechLattice.carrier := by
    apply constructionBLattice_carrier_le_leechLattice_carrier
    rw [BinaryGolay.constructionBLattice_carrier, ConstructionB.intCast_mem_lattice]
    exact ⟨hbx_mod2 ▸ hd, hbx_sum⟩
  refine ⟨fun i ↦ (bx i : ℚ), hx_mem, ?_⟩
  have hsub_eq : (fun i ↦ ((2 * b i + 1 : ℤ) : ℚ) / 2) - (2 : ℚ) • (fun i ↦ (bx i : ℚ)) =
      fun i ↦ (y i : ℚ) / 2 := by
    ext i
    have h4 : (4 : ℚ) * (bx i : ℚ) = (a i : ℚ) - (y i : ℚ) := by exact_mod_cast hbx_eq i
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, a] at h4 ⊢
    linarith
  rw [hsub_eq, leechLattice_form_intCast_div_two]
  have hy₀_sq : ∑ i : Fin 24, y₀ i ^ 2 = 24 + 8 * (hammingNorm v' : ℤ) := by
    have hpt : ∀ i : Fin 24, y₀ i ^ 2 = 1 + 8 * ((v' i).val : ℤ) := by
      intro i
      rcases zmod2_eq_zero_or_one (c i) with hc | hc <;>
        rcases zmod2_eq_zero_or_one (v' i) with hv | hv <;>
        simp [y₀, hc, hv, ZMod.val_one]
    have hwt_v' : ∑ i : Fin 24, ((v' i).val : ℤ) = (hammingNorm v' : ℤ) := sum_zmod2_val v'
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, ← Finset.mul_sum, hwt_v']; ring
  have hy_sq : ∑ i : Fin 24, y i ^ 2 ≤ 64 := by
    have hpt : ∀ i : Fin 24, y i ^ 2 =
        y₀ i ^ 2 + (if i = i₀ then (y₀ i₀ + delta) ^ 2 - y₀ i₀ ^ 2 else 0) := by
      intro i; by_cases hi : i = i₀ <;> simp [y, hi]
    rw [Finset.sum_congr rfl (fun i _ ↦ hpt i), Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true, hy₀_sq]
    have hy₀i₀ : y₀ i₀ = 3 ∨ y₀ i₀ = -3 := by
      rcases zmod2_eq_zero_or_one (c i₀) with hc | hc <;> simp [y₀, hc, hi₀_eq]
    have hdelta_le : (y₀ i₀ + delta) ^ 2 - y₀ i₀ ^ 2 ≤ 16 := by
      rcases hy₀i₀ with h | h
      · simp only [delta, h, ite_true]; split_ifs <;> norm_num
      · simp only [delta, h, show (-3 : ℤ) ≠ 3 by decide, ite_false]; split_ifs <;> norm_num
    omega
  have hy_sq_q : ((∑ i : Fin 24, y i ^ 2 : ℤ) : ℚ) ≤ 64 := by exact_mod_cast hy_sq
  linarith

/-- Helper for `z ∈ K` when `z mod 2` has weight `0`, `8`, or `12`. -/
private theorem exists_norm_sub_two_smul_le_eight_even_le_twelve {b : Fin 24 → ℤ}
    (hb : (fun i ↦ (b i : ZMod 2)) ∈ BinaryGolay.code)
    (hsum : 4 ∣ ∑ i, b i)
    (hwt : hammingNorm (fun i ↦ (b i : ZMod 2)) = 0 ∨
      hammingNorm (fun i ↦ (b i : ZMod 2)) = 8 ∨
      hammingNorm (fun i ↦ (b i : ZMod 2)) = 12) :
    ∃ x ∈ leechLattice.carrier,
      leechLattice.form ((fun i ↦ (b i : ℚ)) - (2 : ℚ) • x)
        ((fun i ↦ (b i : ℚ)) - (2 : ℚ) • x) ≤ 8 := by
  classical
  let c : Fin 24 → ZMod 2 := fun i ↦ (b i : ZMod 2)
  let u : Fin 24 → ZMod 2 := fun i ↦ (((b i - (c i).val) / 2 : ℤ) : ZMod 2)
  have hu_mod4 : ∀ i : Fin 24, b i % 4 = (c i).val + 2 * (u i).val := by
    intro i
    have hci : b i % 2 = (c i).val := by
      have h := ZMod.val_intCast (n := 2) (b i); simpa [c] using h.symm
    have hui : ((b i - (c i).val) / 2) % 2 = (u i).val := by
      have h := ZMod.val_intCast (n := 2) ((b i - (c i).val) / 2); simpa [u] using h.symm
    omega
  -- Given `d ∈ G₂₄`, the representative `y₀ i ∈ {-1, 0, 1, 2}` has `y₀ i ≡ b i - 2 d_i (mod 4)`.
  -- If `∃ i` with `y₀ i = 2`, we can negate `y₀ i` to `-2` to fix `∑ (b - y) mod 8` at zero cost!
  have build_from_d (d : Fin 24 → ZMod 2) (hd : d ∈ BinaryGolay.code) :
      let u' := u + d
      let y₀ : Fin 24 → ℤ := fun i ↦
        if c i = 0 then (if u' i = 0 then 0 else 2) else (if u' i = 0 then 1 else -1)
      (∀ i, (b i - y₀ i) % 4 = 2 * (d i).val) ∧
      (∑ i : Fin 24, y₀ i ^ 2 = (hammingNorm c : ℤ) +
        4 * ((Finset.univ.filter fun i ↦ c i = 0 ∧ u' i ≠ 0).card : ℤ)) := by
    intro u' y₀
    refine ⟨fun i ↦ ?_, ?_⟩
    · have h4 := hu_mod4 i
      rcases zmod2_eq_zero_or_one (c i) with hc | hc <;>
        rcases zmod2_eq_zero_or_one (u i) with hu | hu <;>
        rcases zmod2_eq_zero_or_one (d i) with hd | hd <;>
        simp only [u', y₀, Pi.add_apply, hc, hu, hd, ZMod.val_zero, ZMod.val_one,
          add_zero, zero_add, CharTwo.add_self_eq_zero, ite_true, ite_false, one_ne_zero
          ] at h4 ⊢ <;> omega
    · have hpt : ∀ i : Fin 24, y₀ i ^ 2 =
          (if c i ≠ 0 then 1 else 0) + 4 * (if c i = 0 ∧ u' i ≠ 0 then 1 else 0) := by
        intro i
        rcases zmod2_eq_zero_or_one (c i) with hc | hc <;>
          rcases zmod2_eq_zero_or_one (u' i) with hu | hu <;>
          simp [y₀, hc, hu]
      simp_rw [hpt]
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_boole, hammingNorm]
  -- Helper: given any `y : Fin 24 → ℤ` and `d ∈ G₂₄` with `(b i - y i) % 4 = 2 * (d i).val`,
  -- `8 ∣ ∑ (b - y)`, and `∑ y_i^2 ≤ 16`, we immediately produce `x ∈ K ⊂ Λ` with `‖b - 2x‖² ≤ 8`.
  have finish_even (d : Fin 24 → ZMod 2) (hd : d ∈ BinaryGolay.code) (y : Fin 24 → ℤ)
      (hmod : ∀ i, (b i - y i) % 4 = 2 * (d i).val)
      (h8 : 8 ∣ ∑ i : Fin 24, (b i - y i))
      (hsq : ∑ i : Fin 24, y i ^ 2 ≤ 16) :
      ∃ x ∈ leechLattice.carrier,
        leechLattice.form ((fun i ↦ (b i : ℚ)) - (2 : ℚ) • x)
          ((fun i ↦ (b i : ℚ)) - (2 : ℚ) • x) ≤ 8 := by
    have hdiv2 : ∀ i, 2 ∣ b i - y i := fun i ↦ by have := hmod i; omega
    let bx : Fin 24 → ℤ := fun i ↦ (b i - y i) / 2
    have hbx_eq : ∀ i, 2 * bx i = b i - y i := fun i ↦ Int.mul_ediv_cancel' (hdiv2 i)
    have hbx_mod2 : (fun i ↦ (bx i : ZMod 2)) = d := by
      ext i
      have h4 := hmod i
      have h2 := hbx_eq i
      have hm : bx i % 2 = (d i).val := by omega
      have hcast : (bx i : ZMod 2) = ((bx i % 2 : ℤ) : ZMod 2) := (ZMod.intCast_mod (bx i) 2).symm
      rw [hcast, hm, Int.cast_natCast, ZMod.natCast_zmod_val]
    have hbx_sum : 4 ∣ ∑ i : Fin 24, bx i := by
      have h2sum : 2 * ∑ i : Fin 24, bx i = ∑ i : Fin 24, (b i - y i) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ hbx_eq i
      omega
    refine ⟨fun i ↦ (bx i : ℚ), constructionBLattice_carrier_le_leechLattice_carrier ?_, ?_⟩
    · rw [BinaryGolay.constructionBLattice_carrier, ConstructionB.intCast_mem_lattice]
      exact ⟨hbx_mod2 ▸ hd, hbx_sum⟩
    · have hsub : (fun i ↦ (b i : ℚ)) - (2 : ℚ) • (fun i ↦ (bx i : ℚ)) = fun i ↦ (y i : ℚ) := by
        ext i
        have h2q : (2 : ℚ) * (bx i : ℚ) = (b i : ℚ) - (y i : ℚ) := by exact_mod_cast hbx_eq i
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        linarith
      rw [hsub, leechLattice_form_intCast]
      have hsq_q : ((∑ i : Fin 24, y i ^ 2 : ℤ) : ℚ) ≤ 16 := by exact_mod_cast hsq
      linarith
  -- Helper: from `y₀` with `4 ∣ ∑ (b - y₀)` and an index `i₀` where `y₀ i₀ = 2` (or `y₀ i₀ = ±1`,
  -- or `y₀ i₀ = 0`), adjust `y₀ i₀` by `±4` if needed to get `8 ∣ ∑ (b - y)`.
  have mod4_sum (d : Fin 24 → ZMod 2) (hd : d ∈ BinaryGolay.code) (y₀ : Fin 24 → ℤ)
      (hmod : ∀ i, (b i - y₀ i) % 4 = 2 * (d i).val) :
      4 ∣ ∑ i : Fin 24, (b i - y₀ i) := by
    have h1 : ∑ i : Fin 24, (b i - y₀ i) ≡ ∑ i : Fin 24, (2 * ((d i).val : ℤ)) [ZMOD 4] :=
      int_modEq_sum Finset.univ fun i _ ↦ by
        change (b i - y₀ i) % 4 = (2 * ((d i).val : ℤ)) % 4
        rw [hmod i]; have := (d i).val_lt; omega
    have hwt_d : ∑ i : Fin 24, ((d i).val : ℤ) = (hammingNorm d : ℤ) := sum_zmod2_val d
    rw [← Finset.mul_sum, hwt_d] at h1
    obtain ⟨qd, hqd⟩ := (BinaryCode.isDoublyEven_iff.mp BinaryGolay.isDoublyEven_code) d hd
    rw [Int.ModEq] at h1
    omega
  rcases hwt with hw0 | hw8 | hw12
  · -- Case `wt(c) = 0`: `cov_rad(G₂₄) ≤ 4`.
    have hc0 : ∀ i, c i = 0 := by
      intro i; by_contra h
      have hpos : 0 < hammingNorm c := Finset.card_pos.mpr ⟨i, by simp [h]⟩
      have hw0' : hammingNorm c = 0 := hw0
      omega
    obtain ⟨d, hd, hdist⟩ := exists_hammingDist_le_four u
    let u' := u + d
    let y₀ : Fin 24 → ℤ := fun i ↦
      if c i = 0 then (if u' i = 0 then 0 else 2) else (if u' i = 0 then 1 else -1)
    have hmod : ∀ i, (b i - y₀ i) % 4 = 2 * (d i).val := (build_from_d d hd).1
    have hsq : ∑ i : Fin 24, y₀ i ^ 2 = (hammingNorm c : ℤ) +
        4 * ((Finset.univ.filter fun i ↦ c i = 0 ∧ u' i ≠ 0).card : ℤ) := (build_from_d d hd).2
    have h4 := mod4_sum d hd y₀ hmod
    have hfilt_le : (Finset.univ.filter fun i ↦ c i = 0 ∧ u' i ≠ 0).card ≤ 4 := by
      have hsub : (Finset.univ.filter fun i ↦ c i = 0 ∧ u' i ≠ 0) ⊆
          Finset.univ.filter fun i ↦ u' i ≠ 0 := fun i hi ↦ by simp_all
      have hu'_le : hammingNorm u' ≤ 4 := by rw [hammingNorm_add_eq_hammingDist]; exact hdist
      exact (Finset.card_le_card hsub).trans hu'_le
    by_cases h8 : 8 ∣ ∑ i : Fin 24, (b i - y₀ i)
    · refine finish_even d hd y₀ hmod h8 ?_
      have hc_eq : hammingNorm c = hammingNorm (fun i ↦ (b i : ZMod 2)) := rfl
      rw [hsq, hc_eq]; omega
    · by_cases hpos : 0 < (Finset.univ.filter fun i ↦ c i = 0 ∧ u' i ≠ 0).card
      · obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp hpos
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi₀
        let y : Fin 24 → ℤ := fun i ↦ if i = i₀ then -y₀ i else y₀ i
        have hy₀i₀ : y₀ i₀ = 2 := by simp [y₀, hi₀.1, hi₀.2]
        refine finish_even d hd y (fun i ↦ ?_) ?_ ?_
        · by_cases hi : i = i₀
          · subst i; simp only [y, ite_true, hy₀i₀]; have := hmod i₀; rw [hy₀i₀] at this; omega
          · simp only [y, hi, ite_false]; exact hmod i
        · have hdiff : ∑ i : Fin 24, (b i - y i) = (∑ i : Fin 24, (b i - y₀ i)) + 4 := by
            have hpt : ∀ i, b i - y i = (b i - y₀ i) + (if i = i₀ then 4 else 0) := by
              intro i; by_cases hi : i = i₀
              · subst i; simp [y, hy₀i₀]; ring
              · simp [y, hi]
            simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
          omega
        · have hsq_eq : ∑ i : Fin 24, y i ^ 2 = ∑ i : Fin 24, y₀ i ^ 2 := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            by_cases hi : i = i₀ <;> simp [y, hi]
          have hc_eq : hammingNorm c = hammingNorm (fun i ↦ (b i : ZMod 2)) := rfl
          omega
      · -- `y₀ = 0`: shift `y 0 = 4`, cost `16`.
        have hy₀_zero : ∀ i, y₀ i = 0 := by
          intro i
          have hmem : i ∉ Finset.univ.filter fun j ↦ c j = 0 ∧ u' j ≠ 0 := by
            intro hm; exact hpos (Finset.card_pos.mpr ⟨i, hm⟩)
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_not] at hmem
          simp [y₀, hc0 i, hmem (hc0 i)]
        let y : Fin 24 → ℤ := fun i ↦ if i = 0 then 4 else 0
        refine finish_even d hd y (fun i ↦ ?_) ?_ ?_
        · by_cases hi : i = 0
          · subst i; simp only [y, ite_true]; have := hmod 0; rw [hy₀_zero 0] at this; omega
          · simp only [y, hi, ite_false]; have hmi := hmod i; rw [hy₀_zero i] at hmi; exact hmi
        · have hdiff : ∑ i : Fin 24, (b i - y i) = (∑ i : Fin 24, (b i - y₀ i)) - 4 := by
            have hpt : ∀ i, b i - y i = (b i - y₀ i) - (if i = 0 then 4 else 0) := by
              intro i; by_cases hi : i = 0 <;> simp [y, hi, hy₀_zero]
            simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
          omega
        · have : ∑ i : Fin 24, y i ^ 2 = 16 := by
            have hpt : ∀ i : Fin 24, y i ^ 2 = if i = 0 then 16 else 0 := by
              intro i; by_cases hi : i = 0 <;> simp [y, hi]
            simp [hpt]
          omega
  · -- Case `wt(c) = 8` (octad): `cov_rad(G₂₄|_{O^c}) ≤ 2`.
    obtain ⟨d, hd, hdist⟩ := exists_hammingDist_compl_octad_le_two hb hw8 u
    let u' := u + d
    let y₀ : Fin 24 → ℤ := fun i ↦
      if c i = 0 then (if u' i = 0 then 0 else 2) else (if u' i = 0 then 1 else -1)
    have hmod : ∀ i, (b i - y₀ i) % 4 = 2 * (d i).val := (build_from_d d hd).1
    have hsq : ∑ i : Fin 24, y₀ i ^ 2 = (hammingNorm c : ℤ) +
        4 * ((Finset.univ.filter fun i ↦ c i = 0 ∧ u' i ≠ 0).card : ℤ) := (build_from_d d hd).2
    have h4 := mod4_sum d hd y₀ hmod
    have hfilt_eq : (Finset.univ.filter fun i ↦ c i = 0 ∧ u' i ≠ 0) =
        Finset.univ.filter fun i ↦ c i = 0 ∧ u i ≠ d i := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, u', Pi.add_apply]
      refine and_congr_right fun _ ↦ ?_
      rcases zmod2_eq_zero_or_one (u i) with h1 | h1 <;>
        rcases zmod2_eq_zero_or_one (d i) with h2 | h2 <;> simp [h1, h2, CharTwo.add_self_eq_zero]
    have hfilt_le : (Finset.univ.filter fun i ↦ c i = 0 ∧ u' i ≠ 0).card ≤ 2 := by
      rw [hfilt_eq]; exact hdist
    by_cases h8 : 8 ∣ ∑ i : Fin 24, (b i - y₀ i)
    · refine finish_even d hd y₀ hmod h8 ?_
      have hc_eq : hammingNorm c = hammingNorm (fun i ↦ (b i : ZMod 2)) := rfl
      rw [hsq, hc_eq]; omega
    · by_cases hpos : 0 < (Finset.univ.filter fun i ↦ c i = 0 ∧ u' i ≠ 0).card
      · obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp hpos
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi₀
        let y : Fin 24 → ℤ := fun i ↦ if i = i₀ then -y₀ i else y₀ i
        have hy₀i₀ : y₀ i₀ = 2 := by simp [y₀, hi₀.1, hi₀.2]
        refine finish_even d hd y (fun i ↦ ?_) ?_ ?_
        · by_cases hi : i = i₀
          · subst i; simp only [y, ite_true, hy₀i₀]; have := hmod i₀; rw [hy₀i₀] at this; omega
          · simp only [y, hi, ite_false]; exact hmod i
        · have hdiff : ∑ i : Fin 24, (b i - y i) = (∑ i : Fin 24, (b i - y₀ i)) + 4 := by
            have hpt : ∀ i, b i - y i = (b i - y₀ i) + (if i = i₀ then 4 else 0) := by
              intro i; by_cases hi : i = i₀
              · subst i; simp [y, hy₀i₀]; ring
              · simp [y, hi]
            simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
          omega
        · have hsq_eq : ∑ i : Fin 24, y i ^ 2 = ∑ i : Fin 24, y₀ i ^ 2 := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            by_cases hi : i = i₀ <;> simp [y, hi]
          have hc_eq : hammingNorm c = hammingNorm (fun i ↦ (b i : ZMod 2)) := rfl
          omega
      · -- No `±2` outside octad: `∑ y₀² = 8`, flip one `±1` in octad to `∓3` (`+8` → `16`).
        have hc_pos : 0 < hammingNorm c := by change 0 < hammingNorm (fun i ↦ (b i : ZMod 2)); omega
        obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp hc_pos
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi₀
        let delta : ℤ := if y₀ i₀ = 1 then -4 else 4
        let y : Fin 24 → ℤ := fun i ↦ if i = i₀ then y₀ i + delta else y₀ i
        have hy₀i₀ : y₀ i₀ = 1 ∨ y₀ i₀ = -1 := by
          rcases zmod2_eq_zero_or_one (u' i₀) with hu | hu <;> simp [y₀, hi₀, hu]
        refine finish_even d hd y (fun i ↦ ?_) ?_ ?_
        · by_cases hi : i = i₀
          · subst i; simp only [y, ite_true, delta]; have hm := hmod i₀
            rcases hy₀i₀ with h | h <;> simp [h] at hm ⊢ <;> omega
          · simp only [y, hi, ite_false]; exact hmod i
        · have hdiff : ∑ i : Fin 24, (b i - y i) = (∑ i : Fin 24, (b i - y₀ i)) - delta := by
            have hpt : ∀ i, b i - y i = (b i - y₀ i) - (if i = i₀ then delta else 0) := by
              intro i; by_cases hi : i = i₀ <;> simp [y, hi]; ring
            simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
          rcases hy₀i₀ with h | h <;> simp only [delta, h] at hdiff ⊢ <;> omega
        · have hpt : ∀ i, y i ^ 2 = y₀ i ^ 2 + (if i = i₀ then 8 else 0) := by
            intro i; by_cases hi : i = i₀
            · subst i; rcases hy₀i₀ with h | h <;> simp [y, delta, h]
            · simp [y, hi]
          rw [Finset.sum_congr rfl (fun i _ ↦ hpt i), Finset.sum_add_distrib]
          simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
          have hc_eq : hammingNorm c = hammingNorm (fun i ↦ (b i : ZMod 2)) := rfl
          omega
  · -- Case `wt(c) = 12` (dodecad): `G₂₄|_{D^c}` is the even-weight hyperplane.
    by_cases heven : Even (Finset.univ.filter fun i ↦ c i = 0 ∧ u i = 1).card
    · obtain ⟨d, hd, hdeq⟩ := exists_eq_on_compl_dodecad hb hw12 u heven
      let u' := u + d
      let y₀ : Fin 24 → ℤ := fun i ↦
        if c i = 0 then (if u' i = 0 then 0 else 2) else (if u' i = 0 then 1 else -1)
      have hmod : ∀ i, (b i - y₀ i) % 4 = 2 * (d i).val := (build_from_d d hd).1
      have hsq : ∑ i : Fin 24, y₀ i ^ 2 = (hammingNorm c : ℤ) +
          4 * ((Finset.univ.filter fun i ↦ c i = 0 ∧ u' i ≠ 0).card : ℤ) :=
        (build_from_d d hd).2
      have h4 := mod4_sum d hd y₀ hmod
      have hfilt0 : (Finset.univ.filter fun i ↦ c i = 0 ∧ u' i ≠ 0).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro i _ h
        apply h.2
        simp [u', hdeq i h.1, CharTwo.add_self_eq_zero]
      by_cases h8 : 8 ∣ ∑ i : Fin 24, (b i - y₀ i)
      · refine finish_even d hd y₀ hmod h8 ?_
        have hc_eq : hammingNorm c = hammingNorm (fun i ↦ (b i : ZMod 2)) := rfl
        rw [hsq, hc_eq]; omega
      · -- Parity flip via `x ∈ s + K`!
        -- Look at `u'` on `D = {i : c i ≠ 0}`: its weight on `D` is even since `4 ∣ ∑ y₀`.
        have hu'_sum_y₀ : ∑ i : Fin 24, y₀ i =
            12 - 2 * ((Finset.univ.filter fun i ↦ c i ≠ 0 ∧ u' i = 1).card : ℤ) := by
          have hpt : ∀ i : Fin 24, y₀ i =
              (if c i ≠ 0 then 1 else 0) - 2 * (if c i ≠ 0 ∧ u' i = 1 then 1 else 0) := by
            intro i
            by_cases hc : c i = 0
            · have hu'0 : u' i = 0 := by simp [u', hdeq i hc, CharTwo.add_self_eq_zero]
              simp [y₀, hc, hu'0]
            · rcases zmod2_eq_zero_or_one (u' i) with h | h <;> simp [y₀, hc, h]
          simp_rw [hpt]
          simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_boole]
          have hw12' : (Finset.univ.filter fun i : Fin 24 ↦ c i ≠ 0).card = 12 := hw12
          rw [hw12']; norm_cast
        have h4_y₀ : 4 ∣ ∑ i : Fin 24, y₀ i := by
          have hsub : ∑ i : Fin 24, (b i - y₀ i) = (∑ i, b i) - ∑ i, y₀ i :=
            Finset.sum_sub_distrib _ _
          omega
        have hu'_even_D : Even (Finset.univ.filter fun i ↦ c i ≠ 0 ∧ u' i = 1).card := by
          have : 2 ∣ (Finset.univ.filter fun i ↦ c i ≠ 0 ∧ u' i = 1).card := by omega
          exact even_iff_two_dvd.mpr this
        -- Apply `exists_eq_on_compl_dodecad` to `D' = c + 1` (the complementary dodecad!).
        let ones : Fin 24 → ZMod 2 := fun _ ↦ 1
        have hones : ones ∈ BinaryGolay.code := allOnes_mem_golay
        let c' : Fin 24 → ZMod 2 := c + ones
        have hc' : c' ∈ BinaryGolay.code := BinaryGolay.code.add_mem hb hones
        have hwc' : hammingNorm c' = 12 := by
          have hset : (Finset.univ.filter fun i ↦ c' i ≠ 0) =
              Finset.univ.filter fun i ↦ c i = 0 := by
            ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, c', ones, Pi.add_apply]
            rcases zmod2_eq_zero_or_one (c i) with h | h <;> simp [h, CharTwo.add_self_eq_zero]
          rw [hammingNorm_eq_card_filter, hset]
          have h2 := Finset.card_filter_add_card_filter_not
            (s := (Finset.univ : Finset (Fin 24))) (p := fun i ↦ c i = 0)
          simp only [Finset.card_univ, Fintype.card_fin] at h2
          have hw12' : (Finset.univ.filter fun i : Fin 24 ↦ ¬c i = 0).card = 12 := hw12
          omega
        have heven' : Even (Finset.univ.filter fun i ↦ c' i = 0 ∧ u' i = 1).card := by
          have hset : (Finset.univ.filter fun i ↦ c' i = 0 ∧ u' i = 1) =
              Finset.univ.filter fun i ↦ c i ≠ 0 ∧ u' i = 1 := by
            ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, c', ones, Pi.add_apply]
            rcases zmod2_eq_zero_or_one (c i) with h | h <;> simp [h, CharTwo.add_self_eq_zero]
          rwa [hset]
        obtain ⟨d₁, hd₁, hd₁_eq⟩ := exists_eq_on_compl_dodecad hc' hwc' u' heven'
        -- Take `d_tot = d + d₁ ∈ G₂₄`, `m_x = 1`, giving `y₁` with `0` on `D`, `±1` on `D^c`.
        let d_tot : Fin 24 → ZMod 2 := d + d₁
        have hd_tot : d_tot ∈ BinaryGolay.code := BinaryGolay.code.add_mem hd hd₁
        let y₁ : Fin 24 → ℤ := fun i ↦ if c i = 0 then (if d₁ i = 0 then -1 else 1) else 0
        have hy₁_mod4 : ∀ i, (b i - y₁ i - 1) % 4 = 2 * (d_tot i).val := by
          intro i
          have h4 := hu_mod4 i
          by_cases hc : c i = 0
          · have hdi : d i = u i := hdeq i hc
            rcases zmod2_eq_zero_or_one (u i) with hu | hu <;>
              rcases zmod2_eq_zero_or_one (d₁ i) with h1 | h1 <;>
              simp only [y₁, d_tot, Pi.add_apply, hc, hdi, hu, h1, ZMod.val_zero,
                ZMod.val_one, add_zero, zero_add, CharTwo.add_self_eq_zero, ite_true, ite_false,
                one_ne_zero] at h4 ⊢ <;> omega
          · have hc'0 : c' i = 0 := by
              have hc1 : c i = 1 := (zmod2_ne_zero_iff _).mp hc
              simp [c', ones, hc1, CharTwo.add_self_eq_zero]
            have h1eq : d₁ i = u' i := hd₁_eq i hc'0
            have hc1 : c i = 1 := (zmod2_ne_zero_iff _).mp hc
            rcases zmod2_eq_zero_or_one (u i) with hu | hu <;>
              rcases zmod2_eq_zero_or_one (d i) with hd | hd <;>
              simp only [y₁, d_tot, u', Pi.add_apply, hc1, h1eq, hu, hd,
                ZMod.val_zero, ZMod.val_one, add_zero, zero_add, CharTwo.add_self_eq_zero,
                ite_true, ite_false, one_ne_zero] at h4 ⊢ <;> omega
        have hy₁_sum : ∑ i : Fin 24, y₁ i =
            -12 + 2 * ((Finset.univ.filter fun i ↦ c i = 0 ∧ d₁ i = 1).card : ℤ) := by
          have hpt : ∀ i : Fin 24, y₁ i =
              -(if c i = 0 then 1 else 0) + 2 * (if c i = 0 ∧ d₁ i = 1 then 1 else 0) := by
            intro i
            by_cases hc : c i = 0
            · rcases zmod2_eq_zero_or_one (d₁ i) with h | h <;> simp [y₁, hc, h]
            · simp [y₁, hc]
          simp_rw [hpt]
          simp only [Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum,
            Finset.sum_boole]
          have h2 := Finset.card_filter_add_card_filter_not
            (s := (Finset.univ : Finset (Fin 24))) (p := fun i ↦ c i = 0)
          simp only [Finset.card_univ, Fintype.card_fin] at h2
          have hw12' : (Finset.univ.filter fun i : Fin 24 ↦ ¬c i = 0).card = 12 := hw12
          have h12 : (Finset.univ.filter fun i : Fin 24 ↦ c i = 0).card = 12 := by omega
          rw [h12]; norm_cast
        have hwt_d1_split : (hammingNorm d₁ : ℤ) =
            ((Finset.univ.filter fun i ↦ c i = 0 ∧ d₁ i = 1).card : ℤ) +
            ((Finset.univ.filter fun i ↦ c i ≠ 0 ∧ u' i = 1).card : ℤ) := by
          have hset1 : (Finset.univ.filter fun i ↦ c i ≠ 0 ∧ d₁ i = 1) =
              Finset.univ.filter fun i ↦ c i ≠ 0 ∧ u' i = 1 := by
            ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            refine and_congr_right fun hc ↦ ?_
            have hc'0 : c' i = 0 := by
              have hc1 : c i = 1 := (zmod2_ne_zero_iff _).mp hc
              simp [c', ones, hc1, CharTwo.add_self_eq_zero]
            rw [hd₁_eq i hc'0]
          rw [← hset1]
          have htot : hammingNorm d₁ =
              (Finset.univ.filter fun i ↦ c i = 0 ∧ d₁ i = 1).card +
              (Finset.univ.filter fun i ↦ c i ≠ 0 ∧ d₁ i = 1).card := by
            have h1 : (Finset.univ.filter fun i ↦ d₁ i ≠ 0) =
                (Finset.univ.filter fun i ↦ c i = 0 ∧ d₁ i = 1) ∪
                (Finset.univ.filter fun i ↦ c i ≠ 0 ∧ d₁ i = 1) := by
              ext i; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and]
              rcases zmod2_eq_zero_or_one (d₁ i) with h | h <;>
                by_cases hc : c i = 0 <;> simp [h, hc]
            rw [hammingNorm_eq_card_filter, h1, Finset.card_union_of_disjoint]
            rw [Finset.disjoint_left]; intro i ha hb
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb; exact hb.1 ha.1
          exact_mod_cast htot
        -- Hence `∑ y₀ ≡ ∑ y₁ (mod 8)` because `4 ∣ hammingNorm d₁`, so `∑ (b - y₁) ≡ 4 (mod 8)`!
        have hy_diff8 : ∑ i : Fin 24, (b i - y₁ i) ≡ 4 [ZMOD 8] := by
          obtain ⟨qd1, hqd1⟩ :=
            BinaryCode.isDoublyEven_iff.mp BinaryGolay.isDoublyEven_code d₁ hd₁
          have hsub0 : ∑ i : Fin 24, (b i - y₀ i) = (∑ i, b i) - ∑ i, y₀ i :=
            Finset.sum_sub_distrib _ _
          have hsub1 : ∑ i : Fin 24, (b i - y₁ i) = (∑ i, b i) - ∑ i, y₁ i :=
            Finset.sum_sub_distrib _ _
          rw [Int.ModEq]
          omega
        -- Build `x ∈ s + K` via `2 x = b - y₁`, i.e., `2 b_x + 1 = b - y₁`.
        have hdiv2 : ∀ i, 2 ∣ b i - y₁ i - 1 := fun i ↦ by have := hy₁_mod4 i; omega
        let bx : Fin 24 → ℤ := fun i ↦ (b i - y₁ i - 1) / 2
        have hbx_eq : ∀ i, 2 * bx i + 1 = b i - y₁ i := fun i ↦ by
          have hd2 := Int.mul_ediv_cancel' (hdiv2 i); dsimp only [bx]; omega
        have hbx_mod2 : (fun i ↦ (bx i : ZMod 2)) = d_tot := by
          ext i
          have h4 := hy₁_mod4 i
          have h2 := hbx_eq i
          have hlt := (d_tot i).val_lt
          have hm : bx i % 2 = (d_tot i).val := by omega
          have hcast : (bx i : ZMod 2) = ((bx i % 2 : ℤ) : ZMod 2) :=
            (ZMod.intCast_mod (bx i) 2).symm
          rw [hcast, hm, Int.cast_natCast, ZMod.natCast_zmod_val]
        have hx_mem : (fun i ↦ ((2 * bx i + 1 : ℤ) : ℚ) / 2) ∈ leechLattice.carrier := by
          rw [mem_leechLattice_carrier_iff_exists]
          refine ⟨1, Or.inr rfl, bx, hbx_mod2 ▸ hd_tot, ?_, rfl⟩
          have hsum_eq : ∑ i : Fin 24, (2 * bx i + 1) = ∑ i : Fin 24, (b i - y₁ i) :=
            Finset.sum_congr rfl fun i _ ↦ hbx_eq i
          simpa [hsum_eq] using hy_diff8
        refine ⟨fun i ↦ ((2 * bx i + 1 : ℤ) : ℚ) / 2, hx_mem, ?_⟩
        have hsub_eq : (fun i ↦ (b i : ℚ)) - (2 : ℚ) • (fun i ↦ ((2 * bx i + 1 : ℤ) : ℚ) / 2) =
            fun i ↦ (y₁ i : ℚ) := by
          ext i
          have h2q : ((2 * bx i + 1 : ℤ) : ℚ) = (b i : ℚ) - (y₁ i : ℚ) := by
            exact_mod_cast hbx_eq i
          simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
          linarith
        rw [hsub_eq, leechLattice_form_intCast]
        have hy₁_sq : ∑ i : Fin 24, y₁ i ^ 2 = 12 := by
          have hpt : ∀ i : Fin 24, y₁ i ^ 2 = if c i = 0 then 1 else 0 := by
            intro i; by_cases hc : c i = 0
            · rcases zmod2_eq_zero_or_one (d₁ i) with h | h <;> simp [y₁, hc, h]
            · simp [y₁, hc]
          simp_rw [hpt]; simp only [Finset.sum_boole]
          have h2 := Finset.card_filter_add_card_filter_not
            (s := (Finset.univ : Finset (Fin 24))) (p := fun i ↦ c i = 0)
          simp only [Finset.card_univ, Fintype.card_fin] at h2
          have hw12' : (Finset.univ.filter fun i : Fin 24 ↦ ¬c i = 0).card = 12 := hw12
          omega
        rw [hy₁_sq]
        norm_num
    · -- Odd weight of `u` on `D^c`: flip one coordinate `i₀ ∈ D^c`, get `wt(u'|_{D^c}) = 1`!
      have hpos_Dc : 0 < (Finset.univ.filter fun i ↦ c i = 0 ∧ u i = 1).card := by
        by_contra h0
        have : (Finset.univ.filter fun i ↦ c i = 0 ∧ u i = 1).card = 0 := by omega
        exact heven (by rw [this]; exact Even.zero)
      obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp hpos_Dc
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi₀
      let u₁ : Fin 24 → ZMod 2 := Function.update u i₀ 0
      have heven₁ : Even (Finset.univ.filter fun i ↦ c i = 0 ∧ u₁ i = 1).card := by
        have hset : (Finset.univ.filter fun i ↦ c i = 0 ∧ u₁ i = 1) =
            (Finset.univ.filter fun i ↦ c i = 0 ∧ u i = 1).erase i₀ := by
          ext i
          by_cases hi : i = i₀
          · subst hi; simp [u₁]
          · simp [u₁, hi]
        have hmem_i₀ : i₀ ∈ Finset.univ.filter fun i ↦ c i = 0 ∧ u i = 1 :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₀⟩
        rw [hset, Finset.card_erase_of_mem hmem_i₀]
        have hge1 : 1 ≤ (Finset.univ.filter fun i ↦ c i = 0 ∧ u i = 1).card := hpos_Dc
        rw [Nat.even_iff] at heven ⊢
        omega
      obtain ⟨d, hd, hdeq⟩ := exists_eq_on_compl_dodecad hb hw12 u₁ heven₁
      let u' := u + d
      let y₀ : Fin 24 → ℤ := fun i ↦
        if c i = 0 then (if u' i = 0 then 0 else 2) else (if u' i = 0 then 1 else -1)
      have hmod : ∀ i, (b i - y₀ i) % 4 = 2 * (d i).val := (build_from_d d hd).1
      have hsq : ∑ i : Fin 24, y₀ i ^ 2 = (hammingNorm c : ℤ) +
          4 * ((Finset.univ.filter fun i ↦ c i = 0 ∧ u' i ≠ 0).card : ℤ) :=
        (build_from_d d hd).2
      have h4 := mod4_sum d hd y₀ hmod
      have hfilt_eq : (Finset.univ.filter fun i ↦ c i = 0 ∧ u' i ≠ 0) = {i₀} := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        by_cases hi : i = i₀
        · subst i
          have hd0 : d i₀ = 0 := by simpa [u₁] using hdeq i₀ hi₀.1
          simp [u', hi₀.1, hi₀.2, hd0]
        · constructor
          · intro h
            have hdi : d i = u i := by simpa [u₁, hi] using hdeq i h.1
            exfalso; exact h.2 (by simp [u', hdi, CharTwo.add_self_eq_zero])
          · intro h; exact absurd h hi
      have hfilt1 : (Finset.univ.filter fun i ↦ c i = 0 ∧ u' i ≠ 0).card = 1 := by
        rw [hfilt_eq, Finset.card_singleton]
      by_cases h8 : 8 ∣ ∑ i : Fin 24, (b i - y₀ i)
      · refine finish_even d hd y₀ hmod h8 ?_
        have hc_eq : hammingNorm c = hammingNorm (fun i ↦ (b i : ZMod 2)) := rfl
        rw [hsq, hc_eq]; omega
      · have hu'i₀ : u' i₀ ≠ 0 := by
          have : i₀ ∈ Finset.univ.filter fun i ↦ c i = 0 ∧ u' i ≠ 0 := by rw [hfilt_eq]; simp
          exact (Finset.mem_filter.mp this).2.2
        have hy₀i₀ : y₀ i₀ = 2 := by simp [y₀, hi₀.1, hu'i₀]
        let y : Fin 24 → ℤ := fun i ↦ if i = i₀ then -y₀ i else y₀ i
        refine finish_even d hd y (fun i ↦ ?_) ?_ ?_
        · by_cases hi : i = i₀
          · subst i; simp only [y, ite_true, hy₀i₀]; have := hmod i₀; rw [hy₀i₀] at this; omega
          · simp only [y, hi, ite_false]; exact hmod i
        · have hdiff : ∑ i : Fin 24, (b i - y i) = (∑ i : Fin 24, (b i - y₀ i)) + 4 := by
            have hpt : ∀ i, b i - y i = (b i - y₀ i) + (if i = i₀ then 4 else 0) := by
              intro i; by_cases hi : i = i₀
              · subst i; simp [y, hy₀i₀]; ring
              · simp [y, hi]
            simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
          omega
        · have hsq_eq : ∑ i : Fin 24, y i ^ 2 = ∑ i : Fin 24, y₀ i ^ 2 := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            by_cases hi : i = i₀ <;> simp [y, hi]
          have hc_eq : hammingNorm c = hammingNorm (fun i ↦ (b i : ZMod 2)) := rfl
          omega

/-- **Mod-`2` coset norm bound for the Leech lattice**: every vector `z ∈ Λ` lies at squared
distance at most `8` from `2 Λ`. -/
public theorem exists_norm_sub_two_smul_le_eight {z : Fin 24 → ℚ} (hz : z ∈ leechLattice.carrier) :
    ∃ x ∈ leechLattice.carrier,
      leechLattice.form (z - (2 : ℚ) • x) (z - (2 : ℚ) • x) ≤ 8 := by
  obtain ⟨m, hm | hm, b, hb, hsum, rfl⟩ := (mem_leechLattice_carrier_iff_exists z).mp hz
  · subst hm
    have hz_eq : (fun i ↦ ((2 * b i + 0 : ℤ) : ℚ) / 2) = fun i ↦ (b i : ℚ) := by
      ext i; push_cast; ring
    rw [hz_eq]
    have h4 : 4 ∣ ∑ i : Fin 24, b i := by
      simp only [add_zero, mul_zero, ← Finset.mul_sum, Int.ModEq] at hsum
      omega
    have hwt := BinaryGolay.hammingNorm_mem hb
    simp only [Finset.mem_insert, Finset.mem_singleton] at hwt
    rcases hwt with hw0 | hw8 | hw12 | hw16 | hw24
    · exact exists_norm_sub_two_smul_le_eight_even_le_twelve hb h4 (Or.inl hw0)
    · exact exists_norm_sub_two_smul_le_eight_even_le_twelve hb h4 (Or.inr (Or.inl hw8))
    · exact exists_norm_sub_two_smul_le_eight_even_le_twelve hb h4 (Or.inr (Or.inr hw12))
    · -- `wt = 16`: subtract `2 • leechShift`, reducing to `wt = 8`!
      let b' : Fin 24 → ℤ := fun i ↦ b i - (if i = 0 then -3 else 1)
      have hb'_eq : (fun i ↦ (b i : ℚ)) - (2 : ℚ) • leechShift = fun i ↦ (b' i : ℚ) := by
        ext i; by_cases hi : i = 0
        · subst hi; simp [b', leechShift_zero]; ring
        · simp [b', hi]
      have hones : (fun _ : Fin 24 ↦ (1 : ZMod 2)) ∈ BinaryGolay.code := allOnes_mem_golay
      have hb'_code : (fun i ↦ (b' i : ZMod 2)) ∈ BinaryGolay.code := by
        have heq : (fun i ↦ (b' i : ZMod 2)) =
            (fun i ↦ (b i : ZMod 2)) + (fun _ ↦ (1 : ZMod 2)) := by
          ext i; by_cases hi : i = 0
          · subst hi; have h3 : (3 : ZMod 2) = 1 := rfl; simp [b', h3]
          · simp [b', hi, CharTwo.sub_eq_add]
        rw [heq]
        exact BinaryGolay.code.add_mem hb hones
      have hb'_sum : 4 ∣ ∑ i : Fin 24, b' i := by
        have h : ∑ i : Fin 24, b' i = (∑ i : Fin 24, b i) - 20 := by
          have hpt : ∀ i : Fin 24, b' i = b i - 1 + (if i = 0 then 4 else 0) := by
            intro i; by_cases hi : i = 0; · simp [b', hi]; ring
            · simp [b', hi]
          simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, Finset.sum_ite_eq',
            Finset.mem_univ, ite_true]
          ring
        omega
      have hb'_wt : hammingNorm (fun i ↦ (b' i : ZMod 2)) = 8 := by
        have hset : (Finset.univ.filter fun i ↦ (b' i : ZMod 2) ≠ 0) =
            Finset.univ.filter fun i ↦ (b i : ZMod 2) = 0 := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          have h1 : (b' i : ZMod 2) = (b i : ZMod 2) + 1 := by
            by_cases hi : i = 0
            · subst hi; have h3 : (3 : ZMod 2) = 1 := rfl; simp [b', h3]
            · simp [b', hi, CharTwo.sub_eq_add]
          rw [h1]
          rcases zmod2_eq_zero_or_one (b i : ZMod 2) with h | h <;>
            simp [h, CharTwo.add_self_eq_zero]
        rw [hammingNorm_eq_card_filter, hset]
        have h2 := Finset.card_filter_add_card_filter_not
          (s := (Finset.univ : Finset (Fin 24))) (p := fun i ↦ (b i : ZMod 2) = 0)
        simp only [Finset.card_univ, Fintype.card_fin] at h2
        have hw16' : (Finset.univ.filter fun i : Fin 24 ↦ ¬(b i : ZMod 2) = 0).card = 16 := hw16
        omega
      obtain ⟨x', hx', hle⟩ :=
        exists_norm_sub_two_smul_le_eight_even_le_twelve hb'_code hb'_sum (Or.inr (Or.inl hb'_wt))
      refine ⟨x' + leechShift, add_mem hx' leechShift_mem_leechLattice_carrier, ?_⟩
      have heq : (fun i ↦ (b i : ℚ)) - (2 : ℚ) • (x' + leechShift) =
          (fun i ↦ (b' i : ℚ)) - (2 : ℚ) • x' := by
        rw [smul_add, ← sub_sub, sub_right_comm, hb'_eq]
      rwa [heq]
    · -- `wt = 24`: subtract `2 • leechShift`, reducing to `wt = 0`!
      let b' : Fin 24 → ℤ := fun i ↦ b i - (if i = 0 then -3 else 1)
      have hb'_eq : (fun i ↦ (b i : ℚ)) - (2 : ℚ) • leechShift = fun i ↦ (b' i : ℚ) := by
        ext i; by_cases hi : i = 0
        · subst hi; simp [b', leechShift_zero]; ring
        · simp [b', hi]
      have hones : (fun _ : Fin 24 ↦ (1 : ZMod 2)) ∈ BinaryGolay.code := allOnes_mem_golay
      have hb'_code : (fun i ↦ (b' i : ZMod 2)) ∈ BinaryGolay.code := by
        have heq : (fun i ↦ (b' i : ZMod 2)) =
            (fun i ↦ (b i : ZMod 2)) + (fun _ ↦ (1 : ZMod 2)) := by
          ext i; by_cases hi : i = 0
          · subst hi; have h3 : (3 : ZMod 2) = 1 := rfl; simp [b', h3]
          · simp [b', hi, CharTwo.sub_eq_add]
        rw [heq]
        exact BinaryGolay.code.add_mem hb hones
      have hb'_sum : 4 ∣ ∑ i : Fin 24, b' i := by
        have h : ∑ i : Fin 24, b' i = (∑ i : Fin 24, b i) - 20 := by
          have hpt : ∀ i : Fin 24, b' i = b i - 1 + (if i = 0 then 4 else 0) := by
            intro i; by_cases hi : i = 0; · simp [b', hi]; ring
            · simp [b', hi]
          simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, Finset.sum_ite_eq',
            Finset.mem_univ, ite_true]
          ring
        omega
      have hb'_wt : hammingNorm (fun i ↦ (b' i : ZMod 2)) = 0 := by
        have hset : (Finset.univ.filter fun i ↦ (b' i : ZMod 2) ≠ 0) =
            Finset.univ.filter fun i ↦ (b i : ZMod 2) = 0 := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          have h1 : (b' i : ZMod 2) = (b i : ZMod 2) + 1 := by
            by_cases hi : i = 0
            · subst hi; have h3 : (3 : ZMod 2) = 1 := rfl; simp [b', h3]
            · simp [b', hi, CharTwo.sub_eq_add]
          rw [h1]
          rcases zmod2_eq_zero_or_one (b i : ZMod 2) with h | h <;>
            simp [h, CharTwo.add_self_eq_zero]
        rw [hammingNorm_eq_card_filter, hset]
        have h2 := Finset.card_filter_add_card_filter_not
          (s := (Finset.univ : Finset (Fin 24))) (p := fun i ↦ (b i : ZMod 2) = 0)
        simp only [Finset.card_univ, Fintype.card_fin] at h2
        have hw24' : (Finset.univ.filter fun i : Fin 24 ↦ ¬(b i : ZMod 2) = 0).card = 24 := hw24
        omega
      obtain ⟨x', hx', hle⟩ :=
        exists_norm_sub_two_smul_le_eight_even_le_twelve hb'_code hb'_sum (Or.inl hb'_wt)
      refine ⟨x' + leechShift, add_mem hx' leechShift_mem_leechLattice_carrier, ?_⟩
      have heq : (fun i ↦ (b i : ℚ)) - (2 : ℚ) • (x' + leechShift) =
          (fun i ↦ (b' i : ℚ)) - (2 : ℚ) • x' := by
        rw [smul_add, ← sub_sub, sub_right_comm, hb'_eq]
      rwa [heq]
  · subst hm
    exact exists_norm_sub_two_smul_le_eight_odd hb hsum

end PaperLib.LinearAlgebra.IntegralLattice.DeepHole
