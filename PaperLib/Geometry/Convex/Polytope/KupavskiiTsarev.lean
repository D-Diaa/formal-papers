/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Geometry.Convex.Polytope.BinaryScalarProduct

import PaperLib.Geometry.Convex.Polytope.BinarySliceStability
import PaperLib.Geometry.Convex.Polytope.KupavskiiWeltge
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# The Kupavskii–Tsarev Stability Theorem and Kupavskii–Weltge Bound

This module proves the Kupavskii–Tsarev stability theorem for spanning binary scalar product pairs
(`Convex.kupavskiiTsarev_binaryScalarProduct_card_mul_le`, *European J. Combin.* **135**, 104376,
2026) under standard Lean axioms and derives its unconditional and coordinate consequences:

1. **Kupavskii–Tsarev stability bound**
   (`Convex.kupavskiiTsarev_binaryScalarProduct_card_mul_le`): for every finite-dimensional real
   inner product space `E` of dimension `d = Module.finrank ℝ E` and every spanning binary scalar
   product pair `A, B : Finset E` satisfying `d + 2 ≤ A.card` and `d + 2 ≤ B.card`,
   `A.card * B.card ≤ d * 2 ^ d + 2 * d`.
2. **Kupavskii–Weltge binary scalar product bound**
   (`Convex.kupavskiiWeltge_binaryScalarProduct_card_mul_le`,
   *J. Combin. Theory Ser. B* **156**, 18–30, 2022): for every finite-dimensional real inner
   product space `E` and spanning binary scalar product pair `A, B : Finset E`,
   `A.card * B.card ≤ (Module.finrank ℝ E + 1) * 2 ^ Module.finrank ℝ E`.
3. **Coordinate `dotProduct` formulations** (`Convex.kupavskiiTsarev_dotProduct_card_mul_le` and
   `Convex.kupavskiiWeltge_dotProduct_card_mul_le`) on `Fin d → ℝ`.

Low-dimensional base cases (`finrank ≤ 2`) and hypothesis-sharpness witnesses are formalized in
`PaperLib.Geometry.Convex.Polytope.BinaryScalarProduct`.

## Main declarations

- `Convex.kupavskiiTsarev_binaryScalarProduct_card_mul_le`
- `Convex.kupavskiiWeltge_binaryScalarProduct_card_mul_le`
- `Convex.kupavskiiTsarev_dotProduct_card_mul_le`
- `Convex.kupavskiiWeltge_dotProduct_card_mul_le`
-/

public section

open scoped RealInnerProductSpace

universe u

namespace Convex

/-! ### 1. Codimension-one slice stability (`dim(span A₀) = d - 1`) -/

section CodimOneSliceStability

private lemma two_pow_ge_mul_two_sub_four {d k : ℕ} (hd6 : 6 ≤ d) (hk : k ≤ d - 1) :
    (k + 2) * (2 * d - 4) ≤ 2 ^ d := by
  have h1 : (k + 2) * (2 * d - 4) ≤ (d + 1) * (2 * d - 4) :=
    Nat.mul_le_mul_right _ (by omega)
  refine h1.trans ?_
  rcases lt_or_ge d 8 with hd8 | hd8
  · interval_cases d <;> decide
  · have h2d2 : 2 * d ^ 2 ≤ 2 ^ d := by
      clear hd6 hk h1
      revert hd8
      induction d with
      | zero => intro hd8; omega
      | succ m ih =>
        intro hd8
        rcases eq_or_lt_of_le hd8 with heq | hm8
        · have hm7 : m = 7 := by omega
          subst hm7; decide
        · have hm_ih := ih (by omega)
          calc 2 * (m + 1) ^ 2 ≤ 2 * (2 * m ^ 2) := by
                have h1 : (m + 1) ^ 2 ≤ 2 * m ^ 2 := by
                  have : 2 * m + 1 ≤ m ^ 2 := by nlinarith
                  nlinarith
                exact Nat.mul_le_mul_left 2 h1
            _ ≤ 2 * 2 ^ m := Nat.mul_le_mul_left 2 hm_ih
            _ = 2 ^ (m + 1) := (pow_succ' 2 m).symm
    have hle : (d + 1) * (2 * d - 4) ≤ 2 * d ^ 2 := by
      have : 2 * d - 4 ≤ 2 * d - 2 := by omega
      calc (d + 1) * (2 * d - 4) ≤ (d + 1) * (2 * d - 2) := Nat.mul_le_mul_left _ this
        _ = 2 * ((d + 1) * (d - 1)) := by
            have : 2 * d - 2 = 2 * (d - 1) := by omega
            rw [this]; ring
        _ ≤ 2 * d ^ 2 := by
            refine Nat.mul_le_mul_left 2 ?_
            calc (d + 1) * (d - 1) = d * (d - 1) + (d - 1) := by ring
              _ ≤ d * (d - 1) + d := Nat.add_le_add_left (by omega) _
              _ = d * (d - 1 + 1) := by ring
              _ = d ^ 2 := by rw [Nat.sub_add_cancel (by omega), sq]
    exact hle.trans h2d2

private lemma sq_le_two_pow {d : ℕ} (hd : 4 ≤ d) : d ^ 2 ≤ 2 ^ d := by
  revert hd
  induction d with
  | zero => intro hd; omega
  | succ m ih =>
    intro hd
    rcases eq_or_lt_of_le hd with heq | hm4
    · have hm3 : m = 3 := by omega
      subst hm3; decide
    · have hm_ih := ih (by omega)
      have hstep : (m + 1) ^ 2 ≤ 2 * m ^ 2 := by
        have : 2 * m + 1 ≤ m ^ 2 := by nlinarith
        nlinarith
      exact hstep.trans ((Nat.mul_le_mul_left 2 hm_ih).trans_eq (pow_succ' 2 m).symm)

private lemma two_pow_pred_add_two_mul_sub_four_le {d : ℕ} (hd : 4 ≤ d) :
    2 ^ (d - 1) + (2 * d - 4) ≤ 2 ^ d := by
  have hsq := sq_le_two_pow hd
  have h2 : 2 * 2 ^ (d - 1) = 2 ^ d := by
    conv_rhs => rw [show d = (d - 1) + 1 by omega, pow_succ']
  have hlin : 2 * (2 * d - 4) ≤ d ^ 2 := by
    have : 4 * d ≤ d ^ 2 + 8 := by nlinarith
    omega
  omega

private lemma two_mul_pred_lt_two_pow {d : ℕ} (hd : 4 ≤ d) :
    2 * (d - 1) < 2 ^ d := by
  have hsq := sq_le_two_pow hd
  have hlt : 2 * (d - 1) < d ^ 2 := by
    have : 2 * d < d ^ 2 + 2 := by nlinarith
    omega
  omega

private lemma two_pow_pred_succ_mul_two_mul_pred_le {d : ℕ} (hd : 4 ≤ d) :
    (2 ^ (d - 1) + 1) * (2 * d - 1) ≤ d * 2 ^ d + 2 * d := by
  have hp_pos : 1 ≤ 2 ^ (d - 1) := Nat.one_le_two_pow
  have h2d : 2 * 2 ^ (d - 1) = 2 ^ d := by
    conv_rhs => rw [show d = (d - 1) + 1 by omega, pow_succ']
  have hexp : (2 ^ (d - 1) + 1) * (2 * d - 1) + 2 ^ (d - 1) + 1 =
      d * (2 * 2 ^ (d - 1)) + 2 * d := by
    zify [show 1 ≤ 2 * d by omega]
    ring
  rw [h2d] at hexp
  omega

private lemma four_mul_sq_le_mul_two_pow {d : ℕ} (hd : 4 ≤ d) : 4 * d ^ 2 ≤ d * 2 ^ d := by
  have hlin : 4 * d ≤ 2 ^ d := by
    revert hd
    induction d with
    | zero => intro hd; omega
    | succ k ih =>
      intro hd
      rcases eq_or_lt_of_le hd with heq | hk4
      · have hk3 : k = 3 := by omega
        subst hk3; decide
      · have hk_ih := ih (by omega)
        rw [pow_succ']
        omega
  calc 4 * d ^ 2 = d * (4 * d) := by ring
    _ ≤ d * 2 ^ d := Nat.mul_le_mul_left d hlin

private lemma thirty_six_mul_le_two_pow {d : ℕ} (hd : 9 ≤ d) : 36 * d ≤ 2 ^ d := by
  revert hd
  induction d with
  | zero => intro hd; omega
  | succ k ih =>
    intro hd
    rcases eq_or_lt_of_le hd with heq | hk9
    · have hk8 : k = 8 := by omega
      subst hk8; decide
    · have hk_ih := ih (by omega)
      rw [pow_succ']
      omega

private lemma six_mul_sub_seventeen_sq_le {d : ℕ} (hd : 5 ≤ d) :
    (6 * d - 17) ^ 2 ≤ d * 2 ^ d + 2 * d := by
  rcases lt_or_ge d 9 with hd9 | hd9
  · interval_cases d <;> decide
  · have h1 : (6 * d - 17) ^ 2 ≤ 36 * d ^ 2 := by
      calc (6 * d - 17) ^ 2 ≤ (6 * d) ^ 2 := Nat.pow_le_pow_left (Nat.sub_le _ _) 2
        _ = 36 * d ^ 2 := by ring
    calc (6 * d - 17) ^ 2 ≤ 36 * d ^ 2 := h1
      _ = d * (36 * d) := by ring
      _ ≤ d * 2 ^ d := Nat.mul_le_mul_left d (thirty_six_mul_le_two_pow hd9)
      _ ≤ d * 2 ^ d + 2 * d := Nat.le_add_right _ _

private lemma vectorSpan_eq_span_of_zero_mem {E : Type*} [AddCommGroup E] [Module ℝ E]
    {S : Finset E} (h0 : (0 : E) ∈ S) :
    vectorSpan ℝ (S : Set E) = Submodule.span ℝ (S : Set E) := by
  rw [vectorSpan_eq_span_vsub_set_right ℝ (Finset.mem_coe.mpr h0)]
  congr 1
  ext x
  simp [vsub_eq_sub]

private lemma one_add_pred_mul_sliceOne_le_sliceZero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [DecidableEq E]
    {d k : ℕ} {A' B' Z : Finset E} {b_d a₁_ref : E} (V₁ : Submodule ℝ E)
    (hd4 : 4 ≤ d) (hk_ge2 : 2 ≤ k) (hk_lt_d : k < d)
    (hdim : Module.finrank ℝ E = d) (hk_def : Module.finrank ℝ V₁ = k)
    (hmax' : IsMaximalInnerBinaryPair ℝ (A' : Set E) (B' : Set E))
    (hbdB' : b_d ∈ B') (ha₁_ref : a₁_ref ∈ binarySliceOne A' b_d)
    (hphi_opt' : ∀ b ∈ B', b ≠ 0 →
      max (Module.finrank ℝ (vectorSpan ℝ (binarySliceZero A' b : Set E)))
          (Module.finrank ℝ (vectorSpan ℝ (binarySliceOne A' b : Set E))) ≤
        max (Module.finrank ℝ (vectorSpan ℝ (binarySliceZero A' b_d : Set E)))
            (Module.finrank ℝ (vectorSpan ℝ (binarySliceOne A' b_d : Set E))))
    (hmu_opt' : ∀ b ∈ B', b ≠ 0 →
      max (Module.finrank ℝ (vectorSpan ℝ (binarySliceZero A' b : Set E)))
          (Module.finrank ℝ (vectorSpan ℝ (binarySliceOne A' b : Set E))) =
        max (Module.finrank ℝ (vectorSpan ℝ (binarySliceZero A' b_d : Set E)))
            (Module.finrank ℝ (vectorSpan ℝ (binarySliceOne A' b_d : Set E))) →
      (binarySliceOne A' b_d).card ≤
        min (binarySliceZero A' b).card (binarySliceOne A' b).card)
    (hr_eq : Module.finrank ℝ (Submodule.span ℝ (binarySliceZero A' b_d : Set E)) = d - 1)
    (haff_eq : Module.finrank ℝ (vectorSpan ℝ (binarySliceOne A' b_d : Set E)) = d - k)
    (hZ_def : Z = A'.image (fun a ↦ (V₁.starProjection a : E)))
    (hZ_sub_V₁ : (Z : Set E) ⊆ V₁) (hspan_Z : Submodule.span ℝ (Z : Set E) = V₁)
    (h0_Z : (0 : E) ∈ Z) (hZ_card : Z.card = k + 1)
    (hbd_V₁ : b_d ∈ V₁)
    (hA₁_proj : ∀ a₁ ∈ binarySliceOne A' b_d,
      (V₁.starProjection a₁ : E) = V₁.starProjection a₁_ref) :
    1 + (k - 1) * (binarySliceOne A' b_d).card ≤ (binarySliceZero A' b_d).card := by
  have hpair' := hmax'.isInnerBinaryScalarProductPair ℝ
  have h0A' : (0 : E) ∈ A' := hmax'.zero_mem_left
  let A₀ := binarySliceZero A' b_d
  let A₁ := binarySliceOne A' b_d
  have h0_A₀ : (0 : E) ∈ A₀ := mem_binarySliceZero.mpr ⟨h0A', inner_zero_left b_d⟩
  obtain ⟨Φ, hΦ⟩ := exists_dualEvalEquiv_of_card_eq_finrank_succ V₁ hZ_sub_V₁ hspan_Z h0_Z
    (hZ_card.trans (congrArg (· + 1) hk_def.symm))
  let v₁ : E := V₁.starProjection a₁_ref
  have href_A' : a₁_ref ∈ A' := (mem_binarySliceOne.mp ha₁_ref).1
  have hv₁_Z : v₁ ∈ Z := hZ_def ▸ Finset.mem_image_of_mem _ href_A'
  have hv₁_bd : ⟪v₁, b_d⟫ = 1 := by
    have h0 := V₁.starProjection_inner_eq_zero a₁_ref b_d hbd_V₁
    rw [inner_sub_left, (mem_binarySliceOne.mp ha₁_ref).2] at h0
    exact (sub_eq_zero.mp h0).symm
  have hv₁_ne0 : v₁ ≠ 0 := fun h0 ↦ by rw [h0, inner_zero_left] at hv₁_bd; norm_num at hv₁_bd
  have hv₁_Z0 : v₁ ∈ Z.erase 0 := Finset.mem_erase.mpr ⟨hv₁_ne0, hv₁_Z⟩
  have hvspan_A₁_eq : vectorSpan ℝ (A₁ : Set E) = V₁ᗮ := by
    have hle : vectorSpan ℝ (A₁ : Set E) ≤ V₁ᗮ := by
      rw [vectorSpan_def, Submodule.span_le]
      rintro _ ⟨x₁, hx₁, x₂, hx₂, rfl⟩
      dsimp only
      rw [vsub_eq_sub]
      have hp0 : V₁.starProjection (x₁ - x₂) = 0 := by
        rw [map_sub, hA₁_proj x₁ hx₁, hA₁_proj x₂ hx₂, sub_self]
      have hm := V₁.sub_starProjection_mem_orthogonal (x₁ - x₂)
      rwa [hp0, sub_zero] at hm
    have hperp_dim : Module.finrank ℝ V₁ᗮ = d - k := by
      have hsum := Submodule.finrank_add_finrank_orthogonal V₁
      rw [hdim, hk_def] at hsum
      omega
    exact Submodule.eq_of_le_of_finrank_eq hle (haff_eq.trans hperp_dim.symm)
  have hphi_bd_eq : max (Module.finrank ℝ (vectorSpan ℝ (A₀ : Set E)))
      (Module.finrank ℝ (vectorSpan ℝ (A₁ : Set E))) = d - 1 := by
    have hdim0 : Module.finrank ℝ (vectorSpan ℝ (A₀ : Set E)) = d - 1 :=
      (congrArg (fun W : Submodule ℝ E ↦ Module.finrank ℝ W)
        (vectorSpan_eq_span_of_zero_mem h0_A₀)).trans hr_eq
    rw [hdim0, haff_eq]
    omega
  let Z_rem : Finset E := (Z.erase 0).erase v₁
  have hZ_rem_card : Z_rem.card = k - 1 := by
    have h1 : Z_rem.card + 1 = (Z.erase 0).card := Finset.card_erase_add_one hv₁_Z0
    have h2 : (Z.erase 0).card + 1 = Z.card := Finset.card_erase_add_one h0_Z
    omega
  let dualVec : ↥(Z.erase 0) → E := fun z ↦ (Φ.symm (Pi.single z (1 : ℝ)) : E)
  have hdual_eval : ∀ (a : E) (z : ↥(Z.erase 0)), a ∈ A' →
      ⟪a, dualVec z⟫ = if (V₁.starProjection a : E) = z.1 then 1 else 0 := by
    intro a z ha
    have h0 := V₁.starProjection_inner_eq_zero a (dualVec z) (Φ.symm _).2
    rw [inner_sub_left] at h0
    rw [sub_eq_zero.mp h0]
    by_cases hp0 : (V₁.starProjection a : E) = 0
    · have hz_ne : (0 : E) ≠ z.1 := (Finset.ne_of_mem_erase z.2).symm
      simp [hp0, hz_ne]
    · let za : ↥(Z.erase 0) := ⟨(V₁.starProjection a : E),
        Finset.mem_erase.mpr ⟨hp0, hZ_def ▸ Finset.mem_image_of_mem _ ha⟩⟩
      let dz := Φ.symm (Pi.single z (1 : ℝ))
      have hev : ⟪za.1, dualVec z⟫ = (Φ dz) za := (hΦ dz za).symm
      have happ : Φ dz = Pi.single z (1 : ℝ) := Φ.apply_symm_apply _
      change ⟪za.1, dualVec z⟫ = if za.1 = z.1 then 1 else 0
      rw [hev, happ]
      by_cases hzz : za = z
      · subst hzz; simp
      · have hval_ne : za.1 ≠ z.1 := fun h ↦ hzz (Subtype.ext h)
        simp [Pi.single_eq_of_ne hzz, hval_ne]
  have hslice_ge_A₁ : ∀ z ∈ Z_rem,
      A₁.card ≤ (A'.filter fun a ↦ (V₁.starProjection a : E) = z).card := by
    intro z hz
    obtain ⟨hz_ne_v₁, hz_Z0⟩ := Finset.mem_erase.mp hz
    let z_sub : ↥(Z.erase 0) := ⟨z, hz_Z0⟩
    let bz := dualVec z_sub
    have hbz_B' : bz ∈ B' := (((isMaximalInnerBinaryPair_iff ℝ).mp hmax').2 bz).mpr
      fun a ha ↦ by
        rw [hdual_eval a z_sub ha]
        split_ifs
        · exact Or.inr rfl
        · exact Or.inl rfl
    have hbz_ne : bz ≠ 0 := fun h0 ↦ by
      have hz_mem : z ∈ A'.image (fun a ↦ (V₁.starProjection a : E)) :=
        hZ_def ▸ Finset.mem_of_mem_erase hz_Z0
      obtain ⟨az, haz, haz_eq⟩ := Finset.mem_image.mp hz_mem
      have hev := hdual_eval az z_sub haz
      change dualVec z_sub = 0 at h0
      rw [h0, inner_zero_right, haz_eq] at hev
      simp [z_sub] at hev
    have hone_eq : binarySliceOne A' bz =
        A'.filter fun a ↦ (V₁.starProjection a : E) = z := by
      ext a
      rw [mem_binarySliceOne, Finset.mem_filter]
      refine ⟨fun ⟨ha, h1⟩ ↦ ⟨ha, ?_⟩, fun ⟨ha, hp⟩ ↦ ⟨ha, ?_⟩⟩
      · have hev := hdual_eval a z_sub ha
        rw [h1] at hev
        split_ifs at hev with hp
        · exact hp
        · norm_num at hev
      · rw [hdual_eval a z_sub ha]
        simp [z_sub, hp]
    have hzero_mem_iff : ∀ a, a ∈ binarySliceZero A' bz ↔
        a ∈ A' ∧ (V₁.starProjection a : E) ≠ z := fun a ↦ by
      rw [mem_binarySliceZero]
      refine ⟨fun ⟨ha, h0⟩ ↦ ⟨ha, fun hp ↦ ?_⟩, fun ⟨ha, hne⟩ ↦ ⟨ha, ?_⟩⟩
      · have hev := hdual_eval a z_sub ha
        rw [h0] at hev
        simp [z_sub, hp] at hev
      · rw [hdual_eval a z_sub ha]
        simp [z_sub, hne]
    let S0z := binarySliceZero A' bz
    have h0_S0z : (0 : E) ∈ S0z := (hzero_mem_iff 0).mpr
      ⟨h0A', by simp [(Finset.ne_of_mem_erase hz_Z0).symm]⟩
    let Wz : Submodule ℝ E := Submodule.span ℝ (S0z : Set E)
    have hvspan_S0z : vectorSpan ℝ (S0z : Set E) = Wz := vectorSpan_eq_span_of_zero_mem h0_S0z
    have hV₁perp_le_Wz : V₁ᗮ ≤ Wz := by
      rw [← hvspan_A₁_eq, ← hvspan_S0z]
      refine vectorSpan_mono ℝ fun a₁ ha₁ ↦ ?_
      rw [Finset.mem_coe, hzero_mem_iff]
      exact ⟨(mem_binarySliceOne.mp ha₁).1, by rw [hA₁_proj a₁ ha₁]; exact hz_ne_v₁.symm⟩
    let Sz : Finset E := (Z.erase 0).erase z
    have hSz_in_Wz : ∀ s ∈ Sz, s ∈ Wz := by
      intro s hs
      obtain ⟨hs_ne_z, hs_Z0⟩ := Finset.mem_erase.mp hs
      have hs_mem : s ∈ A'.image (fun a ↦ (V₁.starProjection a : E)) :=
        hZ_def ▸ Finset.mem_of_mem_erase hs_Z0
      obtain ⟨as, has, has_eq⟩ := Finset.mem_image.mp hs_mem
      have has_Wz : as ∈ Wz :=
        Submodule.subset_span ((hzero_mem_iff as).mpr ⟨has, has_eq ▸ hs_ne_z⟩)
      have hdiff_Wz : as - s ∈ Wz := by
        rw [← has_eq]
        exact hV₁perp_le_Wz (V₁.sub_starProjection_mem_orthogonal as)
      rw [show s = as - (as - s) by abel]
      exact Submodule.sub_mem Wz has_Wz hdiff_Wz
    let G : (↥V₁ᗮ × (↥Sz → ℝ)) →ₗ[ℝ] Wz :=
      { toFun := fun p ↦
          Submodule.inclusion hV₁perp_le_Wz p.1 + ∑ s : ↥Sz, p.2 s • ⟨s.1, hSz_in_Wz s.1 s.2⟩
        map_add' := fun p q ↦ by
          simp only [Prod.fst_add, Prod.snd_add, map_add, Pi.add_apply, add_smul,
            Finset.sum_add_distrib]
          abel
        map_smul' := fun c p ↦ by
          simp only [Prod.smul_fst, Prod.smul_snd, map_smul, Pi.smul_apply, smul_eq_mul, mul_smul,
            RingHom.id_apply, Finset.smul_sum, smul_add] }
    have hG_inj : Function.Injective G := by
      rw [injective_iff_map_eq_zero]
      intro ⟨u, c⟩ hzero
      have hzeroE : u.1 + ∑ s : ↥Sz, c s • s.1 = 0 := by
        simpa [G, Submodule.coe_sum] using congrArg Subtype.val hzero
      have hc0 : c = 0 := by
        funext s₀
        let zs₀ : ↥(Z.erase 0) := ⟨s₀.1, Finset.mem_of_mem_erase s₀.2⟩
        have hu_orth : ⟪u.1, dualVec zs₀⟫ = 0 :=
          (Submodule.mem_orthogonal' V₁ u.1).mp u.2 (dualVec zs₀) (Φ.symm _).2
        have hin := congrArg (fun x : E ↦ ⟪x, dualVec zs₀⟫) hzeroE
        rw [inner_add_left, hu_orth, zero_add, sum_inner, inner_zero_left] at hin
        have hterm : ∀ s : ↥Sz, ⟪c s • s.1, dualVec zs₀⟫ = if s = s₀ then c s₀ else 0 :=
          fun s ↦ by
            rw [real_inner_smul_left]
            let zs : ↥(Z.erase 0) := ⟨s.1, Finset.mem_of_mem_erase s.2⟩
            let dz₀ := Φ.symm (Pi.single zs₀ (1 : ℝ))
            have hev : ⟪zs.1, dualVec zs₀⟫ = (Φ dz₀) zs := (hΦ dz₀ zs).symm
            have happ : Φ dz₀ = Pi.single zs₀ (1 : ℝ) := Φ.apply_symm_apply _
            change c s * ⟪zs.1, dualVec zs₀⟫ = _
            rw [hev, happ]
            by_cases hss : s = s₀
            · subst hss; simp [zs, zs₀]
            · have hzne : zs ≠ zs₀ := fun h ↦
                hss (Subtype.ext (congrArg (fun x : ↥(Z.erase 0) ↦ (x : E)) h))
              simp [Pi.single_eq_of_ne hzne, hss]
        rw [Finset.sum_congr rfl fun s _ ↦ hterm s] at hin
        simpa [Pi.zero_apply] using hin
      subst hc0
      simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, add_zero] at hzeroE
      exact Prod.ext (Subtype.ext hzeroE) rfl
    have hWz_lb : d - 1 ≤ Module.finrank ℝ Wz := by
      have hfin := LinearMap.finrank_le_finrank_of_injective hG_inj
      rw [Module.finrank_prod, Module.finrank_pi] at hfin
      have hperp_dim : Module.finrank ℝ V₁ᗮ = d - k := by
        have hsum := Submodule.finrank_add_finrank_orthogonal V₁
        rw [hdim, hk_def] at hsum; omega
      have hSz_c : Sz.card = k - 1 := by
        have h1 : Sz.card + 1 = (Z.erase 0).card := Finset.card_erase_add_one hz_Z0
        have h2 : (Z.erase 0).card + 1 = Z.card := Finset.card_erase_add_one h0_Z
        omega
      simp only [Fintype.card_coe, hperp_dim, hSz_c] at hfin
      omega
    have hphi_bz_eq : max (Module.finrank ℝ (vectorSpan ℝ (S0z : Set E)))
        (Module.finrank ℝ (vectorSpan ℝ (binarySliceOne A' bz : Set E))) = d - 1 := by
      have hub_bz : max (Module.finrank ℝ (vectorSpan ℝ (S0z : Set E)))
          (Module.finrank ℝ (vectorSpan ℝ (binarySliceOne A' bz : Set E))) ≤
          max (Module.finrank ℝ (vectorSpan ℝ (A₀ : Set E)))
            (Module.finrank ℝ (vectorSpan ℝ (A₁ : Set E))) :=
        hphi_opt' bz hbz_B' hbz_ne
      have hlb_bz : d - 1 ≤ Module.finrank ℝ (vectorSpan ℝ (S0z : Set E)) :=
        hWz_lb.trans_eq (congrArg (fun W : Submodule ℝ E ↦ Module.finrank ℝ W) hvspan_S0z).symm
      rw [hphi_bd_eq] at hub_bz
      exact le_antisymm hub_bz (hlb_bz.trans (le_max_left _ _))
    have hmu : A₁.card ≤ min S0z.card (binarySliceOne A' bz).card :=
      hmu_opt' bz hbz_B' hbz_ne (hphi_bz_eq.trans hphi_bd_eq.symm)
    rw [hone_eq] at hmu
    exact hmu.trans (min_le_right _ _)
  let fib : E → Finset E := fun z ↦ A'.filter fun a ↦ (V₁.starProjection a : E) = z
  have hdisj_fib : (Z_rem : Set E).PairwiseDisjoint fib := by
    intro z₁ _ z₂ _ hne
    exact Finset.disjoint_left.mpr fun a h1 h2 ↦
      hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  have hbi_sub : Z_rem.biUnion fib ⊆ A₀.erase 0 := by
    intro a ha
    obtain ⟨z, hz, ha_fib⟩ := Finset.mem_biUnion.mp ha
    obtain ⟨hz_ne_v₁, hz_Z0⟩ := Finset.mem_erase.mp hz
    obtain ⟨ha_A', hp_z⟩ := Finset.mem_filter.mp ha_fib
    refine Finset.mem_erase.mpr ⟨fun h0 ↦ ?_, ?_⟩
    · rw [h0, map_zero] at hp_z
      exact (Finset.ne_of_mem_erase hz_Z0) hp_z.symm
    · rcases (isInnerBinaryScalarProductPair_iff ℝ).mp hpair' a ha_A' b_d hbdB' with h0 | h1
      · exact mem_binarySliceZero.mpr ⟨ha_A', h0⟩
      · exfalso
        exact hz_ne_v₁ (hp_z.symm.trans (hA₁_proj a (mem_binarySliceOne.mpr ⟨ha_A', h1⟩)))
  have hcard_bi : (k - 1) * A₁.card ≤ (A₀.erase 0).card := by
    calc (k - 1) * A₁.card = ∑ _z ∈ Z_rem, A₁.card := by
          rw [Finset.sum_const, smul_eq_mul, hZ_rem_card]
      _ ≤ ∑ z ∈ Z_rem, (fib z).card := Finset.sum_le_sum hslice_ge_A₁
      _ = (Z_rem.biUnion fib).card := (Finset.card_biUnion hdisj_fib).symm
      _ ≤ (A₀.erase 0).card := Finset.card_le_card hbi_sub
  have her0 : (A₀.erase 0).card + 1 = A₀.card := Finset.card_erase_add_one h0_A₀
  change 1 + (k - 1) * A₁.card ≤ A₀.card
  omega

private lemma card_mul_le_of_finrank_sliceZero_eq_sub_one {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {d : ℕ} {A' B' : Finset E} {b_d a₁_ref : E}
    (hd3 : 3 ≤ d) (hdim : Module.finrank ℝ E = d)
    (hsA' : Submodule.span ℝ (A' : Set E) = ⊤)
    (hsB' : Submodule.span ℝ (B' : Set E) = ⊤)
    (hmax' : IsMaximalInnerBinaryPair ℝ (A' : Set E) (B' : Set E))
    (hB'_lb : d + 2 ≤ B'.card) (hB'_card_le : B'.card ≤ A'.card)
    (hbdB' : b_d ∈ B') (hbd_ne' : b_d ≠ 0)
    (ha₁_ref : a₁_ref ∈ binarySliceOne A' b_d)
    (hcard_le' : (binarySliceOne A' b_d).card ≤ (binarySliceZero A' b_d).card)
    (hphi_opt' : ∀ b ∈ B', b ≠ 0 →
      max (Module.finrank ℝ (vectorSpan ℝ (binarySliceZero A' b : Set E)))
          (Module.finrank ℝ (vectorSpan ℝ (binarySliceOne A' b : Set E))) ≤
        max (Module.finrank ℝ (vectorSpan ℝ (binarySliceZero A' b_d : Set E)))
            (Module.finrank ℝ (vectorSpan ℝ (binarySliceOne A' b_d : Set E))))
    (hmu_opt' : ∀ b ∈ B', b ≠ 0 →
      max (Module.finrank ℝ (vectorSpan ℝ (binarySliceZero A' b : Set E)))
          (Module.finrank ℝ (vectorSpan ℝ (binarySliceOne A' b : Set E))) =
        max (Module.finrank ℝ (vectorSpan ℝ (binarySliceZero A' b_d : Set E)))
            (Module.finrank ℝ (vectorSpan ℝ (binarySliceOne A' b_d : Set E))) →
      (binarySliceOne A' b_d).card ≤
        min (binarySliceZero A' b).card (binarySliceOne A' b).card)
    (hr_eq : Module.finrank ℝ (Submodule.span ℝ (binarySliceZero A' b_d : Set E)) = d - 1)
    (h_ih_U₀ : ∀ {X_U Y_U : Finset ↥(Submodule.span ℝ (binarySliceZero A' b_d : Set E))},
      Submodule.span ℝ (X_U : Set ↥(Submodule.span ℝ (binarySliceZero A' b_d : Set E))) = ⊤ →
      Submodule.span ℝ (Y_U : Set ↥(Submodule.span ℝ (binarySliceZero A' b_d : Set E))) = ⊤ →
      IsInnerBinaryScalarProductPair ℝ
        (X_U : Set ↥(Submodule.span ℝ (binarySliceZero A' b_d : Set E)))
        (Y_U : Set ↥(Submodule.span ℝ (binarySliceZero A' b_d : Set E))) →
      (d - 1) + 2 ≤ X_U.card → (d - 1) + 2 ≤ Y_U.card →
      X_U.card * Y_U.card ≤ (d - 1) * 2 ^ (d - 1) + 2 * (d - 1)) :
    A'.card * B'.card ≤ d * 2 ^ d + 2 * d := by
  classical
  have hpair' := hmax'.isInnerBinaryScalarProductPair ℝ
  have h0A' : (0 : E) ∈ A' := hmax'.zero_mem_left
  have h0B' : (0 : E) ∈ B' := hmax'.zero_mem_right
  let A₀ := binarySliceZero A' b_d
  let A₁ := binarySliceOne A' b_d
  let B_hat := signedFlipFinset A₀ A₁ B' a₁_ref
  let π := orthLineProj b_d
  let U₀ : Submodule ℝ E := Submodule.span ℝ (A₀ : Set E)
  let U : Submodule ℝ E := (Submodule.span ℝ ({b_d} : Set E))ᗮ
  let P := B_hat.image π
  have hU₀_orth_bd : ∀ v ∈ U₀, ⟪v, b_d⟫ = 0 := fun v hv ↦ by
    induction hv using Submodule.span_induction with
    | mem a ha => exact (mem_binarySliceZero.mp ha).2
    | zero => exact inner_zero_left b_d
    | add u v _ _ hu hv => rw [inner_add_left, hu, hv, add_zero]
    | smul c u _ hu => rw [real_inner_smul_left, hu, mul_zero]
  have hU₀_eq_U : U₀ = U := by
    have hle : U₀ ≤ U := fun v hv ↦
      Submodule.mem_orthogonal_singleton_iff_inner_left.mpr (hU₀_orth_bd v hv)
    have hU_dim : Module.finrank ℝ U = d - 1 := by
      have hsum := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ ({b_d} : Set E))
      rw [finrank_span_singleton hbd_ne', hdim] at hsum
      change 1 + Module.finrank ℝ U = d at hsum
      omega
    exact Submodule.eq_of_le_of_finrank_eq hle (hr_eq.trans hU_dim.symm)
  -- Every u ∈ P lies in U = U₀, so U₀.starProjection fixes P pointwise and Y = P
  have hP_in_U₀ : ∀ u ∈ P, u ∈ U₀ := by
    intro u hu
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hu
    rw [hU₀_eq_U]
    change _ ∈ (Submodule.span ℝ ({b_d} : Set E))ᗮ
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left]
    exact inner_orthLineProj_right hbd_ne' x
  have hτ_id_on_U₀ : ∀ u ∈ U₀, (U₀.starProjection u : E) = u := fun u hu ↦
    U₀.eq_starProjection_of_mem_orthogonal hu (by simp)
  have hY_eq_P : (P.image U₀.starProjection : Finset E) = P := by
    ext u
    simp only [Finset.mem_image]
    exact ⟨fun ⟨w, hw, heq⟩ ↦ (hτ_id_on_U₀ w (hP_in_U₀ w hw) ▸ heq) ▸ hw,
      fun hu ↦ ⟨u, hu, hτ_id_on_U₀ u (hP_in_U₀ u hu)⟩⟩
  obtain ⟨hA₀_sub, hY_sub, hA₀_span, hY_span, h0_A₀, h0_Y, hpair_Y, _⟩ :
      (A₀ : Set E) ⊆ U₀ ∧ ((P.image U₀.starProjection : Finset E) : Set E) ⊆ U₀ ∧
        Submodule.span ℝ (A₀ : Set E) = U₀ ∧
        Submodule.span ℝ ((P.image U₀.starProjection : Finset E) : Set E) = U₀ ∧
        (0 : E) ∈ A₀ ∧ (0 : E) ∈ (P.image U₀.starProjection : Finset E) ∧
        IsInnerBinaryScalarProductPair ℝ (A₀ : Set E)
          ((P.image U₀.starProjection : Finset E) : Set E) ∧
        Module.finrank ℝ U₀ ≤ Module.finrank ℝ E - 1 :=
    projectedPair_in_span_sliceZero hsA' hsB' hpair' h0A' h0B' hbdB' hbd_ne' ha₁_ref
  rw [hY_eq_P] at hY_sub hY_span h0_Y hpair_Y
  have hA'_sum : A₀.card + A₁.card = A'.card :=
    card_binarySliceZero_add_card_binarySliceOne fun a ha ↦
      (isInnerBinaryScalarProductPair_iff ℝ).mp hpair' a ha b_d hbdB'
  have hpart := projPartition_spec hsA' hsB' hpair' h0B' hbdB' hbd_ne' ha₁_ref
  let B_star := projSingletons B_hat b_d
  let B_zero := projZeroDoubles A₀ B_hat b_d
  let B_one := projOneDoubles A₀ B_hat b_d
  have hr_U₀ : Module.finrank ℝ U₀ = d - 1 := hr_eq
  have hA₁_le_A₀ : A₁.card ≤ A₀.card := hcard_le'
  have hB₀_emp : B_zero = ∅ :=
    projZeroDoubles_eq_empty_of_finrank_eq (by omega) hbd_ne' (by rw [hr_eq, hdim])
  have hB₀_0 : B_zero.card = 0 := by simp [hB₀_emp]
  have hP₀_0 : (B_zero.image π).card = 0 := by simp [hB₀_emp]
  have hP_part : (B_star.image π) ∪ (B_zero.image π) ∪ (B_one.image π) = P :=
    hpart.2.2.2.2.2.2.2.2.1
  have hP_sum : (B_star.image π).card + (B_one.image π).card = P.card := by
    have hc : ((B_star.image π) ∪ (B_zero.image π) ∪ (B_one.image π)).card = P.card :=
      congrArg Finset.card hP_part
    rw [Finset.card_union_of_disjoint
        (Finset.disjoint_union_left.mpr ⟨hpart.2.2.2.2.2.2.1, hpart.2.2.2.2.2.2.2.1⟩),
      Finset.card_union_of_disjoint hpart.2.2.2.2.2.1, hP₀_0, add_zero] at hc
    exact hc
  have hB'_sum_P : B'.card = P.card + (B_one.image π).card := by
    have hB_s : B_star.card + B_zero.card + B_one.card = B'.card := hpart.2.2.2.2.1
    have hs_c : B_star.card = (B_star.image π).card := hpart.2.2.2.2.2.2.2.2.2.1
    have ho_c : B_one.card = 2 * (B_one.image π).card := hpart.2.2.2.2.2.2.2.2.2.2.2.1
    omega
  have hA₀_lb : d ≤ A₀.card := by
    have h1 : Module.finrank ℝ U₀ + 1 ≤ A₀.card :=
      finrank_add_one_le_card_of_span_eq U₀ hA₀_sub hA₀_span h0_A₀
    omega
  have hP_lb : d ≤ P.card := by
    have h1 : Module.finrank ℝ U₀ + 1 ≤ P.card :=
      finrank_add_one_le_card_of_span_eq U₀ hY_sub hY_span h0_Y
    omega
  have hA₀_ub : A₀.card ≤ 2 ^ (d - 1) := by
    have hub : A₀.card ≤ 2 ^ Module.finrank ℝ (vectorSpan ℝ (A₀ : Set E)) :=
      card_le_two_pow_finrank_vectorSpan_of_innerPair (S := A₀) hsB' hpair'
        (fun a ha ↦ (mem_binarySliceZero.mp ha).1)
    have hdim0 : Module.finrank ℝ (vectorSpan ℝ (A₀ : Set E)) = d - 1 :=
      (congrArg (fun W : Submodule ℝ E ↦ Module.finrank ℝ W)
        (vectorSpan_eq_span_of_zero_mem h0_A₀)).trans hr_eq
    rwa [hdim0] at hub
  have hfib_one := projOneDoubles_fiber_pair hsA' hsB' hpair' h0B' hbdB' hbd_ne' ha₁_ref
  have hA₁_card_ub : A₁.card ≤ 2 ^ Module.finrank ℝ (vectorSpan ℝ (A₁ : Set E)) :=
    card_le_two_pow_finrank_vectorSpan_of_innerPair (S := A₁) hsB' hpair'
      (fun a ha ↦ (mem_binarySliceOne.mp ha).1)
  have hdim_sum_one : Module.finrank ℝ (vectorSpan ℝ (A₁ : Set E)) +
      Module.finrank ℝ (Submodule.span ℝ (B_one : Set E)) ≤ d := by
    rw [← hdim]
    refine finrank_vectorSpan_add_finrank_span_le fun y hy x₁ hx₁ x₂ hx₂ ↦ ?_
    rcases hfib_one.1 y hy with h0 | h1
    · rw [h0 x₁ hx₁, h0 x₂ hx₂]
    · rw [h1 x₁ hx₁, h1 x₂ hx₂]
  -- Subcase 3a: P.card = d
  rcases eq_or_lt_of_le hP_lb with hP_eq_d | hP_gt_d
  · let P_one := B_one.image π
    have h0_P₁ : (0 : E) ∈ P_one :=
      Finset.mem_image.mpr ⟨0, hpart.2.2.2.2.2.2.2.2.2.2.2.2.1, map_zero π⟩
    set f := P_one.card
    have hB'_P₁ : B'.card = P.card + f := hB'_sum_P
    have hf2 : 2 ≤ f := by omega
    have hfd : f ≤ d := by omega
    let S := P_one.erase 0
    have hSP : S ⊆ P.erase 0 := by
      refine Finset.erase_subset_erase 0 ?_
      rw [← hP_part]
      exact Finset.subset_union_right
    have hproj_S : ∀ s ∈ S, ∃ b ∈ B_one, (U₀.starProjection b : E) = s := by
      intro s hs
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp (Finset.mem_of_mem_erase hs)
      refine ⟨b, hb, ?_⟩
      have hsp : U₀.starProjection (π b) = U₀.starProjection b :=
        starProjection_span_sliceZero_orthLineProj A' b_d b
      rw [← hsp]
      exact hτ_id_on_U₀ (π b) (hP_in_U₀ (π b) (by
        rw [← hP_part]
        exact Finset.mem_union_right _ (Finset.mem_of_mem_erase hs)))
    have hrank_B₁ : S.card + 1 ≤ Module.finrank ℝ (Submodule.span ℝ (B_one : Set E)) :=
      PaperLib.Convex.card_add_one_le_finrank_span_of_proj_subset U₀ hY_sub hY_span h0_Y
        (by omega) hpart.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hbd_ne' hU₀_orth_bd hSP hproj_S
    have hS_c : S.card + 1 = f := Finset.card_erase_add_one h0_P₁
    have hA₁_le : A₁.card ≤ 2 ^ (d - f) :=
      hA₁_card_ub.trans (Nat.pow_le_pow_right (by omega) (by omega))
    have hA'_le : A'.card ≤ 2 ^ (d - 1) + 2 ^ (d - f) := by omega
    have hB'_eq : B'.card = d + f := by omega
    calc A'.card * B'.card
        ≤ (2 ^ (d - 1) + 2 ^ (d - f)) * (d + f) := by
          rw [hB'_eq]; exact Nat.mul_le_mul_right _ hA'_le
      _ = (d + f) * (2 ^ (d - 1) + 2 ^ (d - f)) := mul_comm _ _
      _ ≤ d * 2 ^ d + 2 * d := PaperLib.Convex.stability_cross_bound hf2 hfd
  -- Subcase 3b: A₀.card = d and d + 1 ≤ P.card
  rcases eq_or_lt_of_le hA₀_lb with hA₀_eq_d | hA₀_gt_d
  · rcases eq_or_lt_of_le hd3 with rfl | hd4
    · -- d = 3, A₀.card = 3
      by_cases hA₁_2 : A₁.card ≤ 2
      · have hA'_5 : A'.card ≤ 5 := by omega
        calc A'.card * B'.card ≤ A'.card * A'.card := Nat.mul_le_mul_left _ hB'_card_le
          _ ≤ 5 * 5 := Nat.mul_le_mul hA'_5 hA'_5
          _ ≤ 3 * 2 ^ 3 + 2 * 3 := by decide
      · have hA₁_3 : A₁.card = 3 := by omega
        have haff_2 : 2 ≤ Module.finrank ℝ (vectorSpan ℝ (A₁ : Set E)) := by
          by_contra! hlt
          have : A₁.card ≤ 2 ^ 1 :=
            hA₁_card_ub.trans (Nat.pow_le_pow_right (by omega) (by omega))
          omega
        have hdim_B₁_1 : Module.finrank ℝ (Submodule.span ℝ (B_one : Set E)) ≤ 1 := by omega
        have hB₁_ub : B_one.card ≤ 2 := by
          have hb := card_le_two_pow_finrank_span_of_signFlip (S := B_one) hsA' hpair'
            (fun s hs ↦ Or.inl (hpart.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hs))
            (by
              rw [isAntipodalFree_iff]
              intro x hx hnx
              by_contra hx0
              exact hpair'.neg_notMem_right hsA'
                (hpart.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hx) hx0
                (hpart.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hnx))
          exact hb.trans (Nat.pow_le_pow_right (by omega) hdim_B₁_1)
        have hP₁_ub : (B_one.image π).card ≤ 1 := by
          have ho_c : B_one.card = 2 * (B_one.image π).card := hpart.2.2.2.2.2.2.2.2.2.2.2.1
          omega
        obtain ⟨X_U, Y_U, _, hcY, hspX, _, hpU⟩ :=
          exists_submodule_binaryPair U₀ hA₀_sub hY_sub hA₀_span hY_span hpair_Y
        have hP_le4 : P.card ≤ 4 := by
          rw [← hcY]
          have hc := hpU.card_le_two_pow hspX
          rwa [hr_eq] at hc
        have hB'_le5 : B'.card ≤ 5 := by omega
        have hA'_eq6 : A'.card = 6 := by omega
        calc A'.card * B'.card ≤ 6 * 5 := by rw [hA'_eq6]; exact Nat.mul_le_mul_left 6 hB'_le5
          _ = 3 * 2 ^ 3 + 2 * 3 := by decide
    · -- d ≥ 4, A₀.card = d
      have hA'_le : A'.card ≤ 2 * d := by omega
      calc A'.card * B'.card ≤ A'.card * A'.card := Nat.mul_le_mul_left _ hB'_card_le
        _ ≤ (2 * d) * (2 * d) := Nat.mul_le_mul hA'_le hA'_le
        _ = 4 * d ^ 2 := by ring
        _ ≤ d * 2 ^ d := four_mul_sq_le_mul_two_pow hd4
        _ ≤ d * 2 ^ d + 2 * d := Nat.le_add_right _ _
  -- Subcase 3c: d + 1 ≤ A₀.card and d + 1 ≤ P.card
  obtain ⟨X_U, Y_U, hcX, hcY, hspX, hspY, hpU⟩ :=
    exists_submodule_binaryPair U₀ hA₀_sub hY_sub hA₀_span hY_span hpair_Y
  have hd4 : 4 ≤ d := by
    by_contra! hd_lt4
    exact kupavskiiTsarev_of_finrank_le_two (E := ↥U₀) (by omega) hspX hspY hpU
      (by omega) (by omega)
  have hih_AP : A₀.card * P.card ≤ (d - 1) * 2 ^ (d - 1) + 2 * (d - 1) := by
    rw [← hcX, ← hcY]
    exact h_ih_U₀ hspX hspY hpU (by omega) (by omega)
  have h2AP : 2 * A₀.card * P.card ≤ (d - 1) * 2 ^ d + 4 * (d - 1) := by
    calc 2 * A₀.card * P.card = 2 * (A₀.card * P.card) := by ring
      _ ≤ 2 * ((d - 1) * 2 ^ (d - 1) + 2 * (d - 1)) := Nat.mul_le_mul_left 2 hih_AP
      _ = (d - 1) * (2 * 2 ^ (d - 1)) + 4 * (d - 1) := by ring
      _ = (d - 1) * 2 ^ d + 4 * (d - 1) := by
          rw [show 2 * 2 ^ (d - 1) = 2 ^ d by
            conv_rhs => rw [show d = (d - 1) + 1 by omega, pow_succ']]
  have hslack : A'.card * B'.card + (A₀.card - A₁.card) * B_star.card =
      2 * A₀.card * P.card + A₁.card * (B_zero.card + B_one.card) :=
    card_mul_add_slack_eq hsA' hsB' hpair' h0B' hbdB' hbd_ne' ha₁_ref hcard_le'
  obtain ⟨hc5_1, _⟩ :
      A₁.card * B_one.card ≤ 2 ^ Module.finrank ℝ E ∧
        A₀.card * (B_zero.card + 2) ≤ 2 ^ Module.finrank ℝ E :=
    card_slice_mul_doubles_le hsA' hsB' hpair' h0B' hbdB' hbd_ne' ha₁_ref
  rw [hdim] at hc5_1
  -- Exact slack inequality: A'*B' + (A₀ - A₁)*B* ≤ (d - 1)*2^d + 4*(d - 1) + A₁*B₁
  have hslack_ub : A'.card * B'.card + (A₀.card - A₁.card) * B_star.card ≤
      (d - 1) * 2 ^ d + 4 * (d - 1) + A₁.card * B_one.card := by
    rw [hB₀_0, zero_add] at hslack
    omega
  have hclose_from_A₁B₁ : A₁.card * B_one.card + (2 * d - 4) ≤ 2 ^ d →
      A'.card * B'.card ≤ d * 2 ^ d + 2 * d := fun hsmall ↦ by
    have htot : (d - 1) * 2 ^ d + 2 ^ d = d * 2 ^ d := by
      calc (d - 1) * 2 ^ d + 2 ^ d = (d - 1 + 1) * 2 ^ d := by ring
        _ = d * 2 ^ d := by rw [Nat.sub_add_cancel (by omega)]
    omega
  have hclose_from_slack : 2 * d - 4 ≤ (A₀.card - A₁.card) * B_star.card →
      A'.card * B'.card ≤ d * 2 ^ d + 2 * d := fun hslk ↦ by
    have htot : (d - 1) * 2 ^ d + 2 ^ d = d * 2 ^ d := by
      calc (d - 1) * 2 ^ d + 2 ^ d = (d - 1 + 1) * 2 ^ d := by ring
        _ = d * 2 ^ d := by rw [Nat.sub_add_cancel (by omega)]
    omega
  let V₁ : Submodule ℝ E := Submodule.span ℝ (B_one : Set E)
  set k := Module.finrank ℝ V₁
  have hk_pos : 1 ≤ k := by
    have hle : Submodule.span ℝ ({b_d} : Set E) ≤ V₁ :=
      Submodule.span_mono (Set.singleton_subset_iff.mpr hpart.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
    have hf := Submodule.finrank_mono hle
    rwa [finrank_span_singleton hbd_ne'] at hf
  have hk_le_d : k ≤ d := hdim ▸ Submodule.finrank_le V₁
  have hB₁_le_pow : B_one.card ≤ 2 ^ k :=
    card_le_two_pow_finrank_span_of_signFlip (S := B_one) hsA' hpair'
      (fun s hs ↦ Or.inl (hpart.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hs))
      (by
        rw [isAntipodalFree_iff]
        intro x hx hnx
        by_contra hx0
        exact hpair'.neg_notMem_right hsA'
          (hpart.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hx) hx0
          (hpart.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hnx))
  have hd_sq_le_pow : d ^ 2 ≤ 2 ^ d := sq_le_two_pow hd4
  have hhalf_pow : 2 ^ (d - 1) + (2 * d - 4) ≤ 2 ^ d :=
    two_pow_pred_add_two_mul_sub_four_le hd4
  -- Split on k = 1, k = d, and 2 ≤ k ≤ d - 1
  rcases eq_or_lt_of_le hk_pos with hk1 | hk_ge2
  · -- k = 1: B_one.card ≤ 2 and A₀.card ≤ 2^(d - 1) - (d - 2)
    have hB₁_le2 : B_one.card ≤ 2 := by rw [← hk1] at hB₁_le_pow; simpa using hB₁_le_pow
    have hA₀_gap : A₀.card + (d - 2) ≤ 2 ^ (d - 1) := by
      by_contra! hgt
      have hm1 : (d + 1) * 2 ^ (d - 1) ≤ (d + 1) * (A₀.card + d - 3) :=
        Nat.mul_le_mul_left (d + 1) (by omega)
      have hm2 : (d + 1) * A₀.card ≤ (d - 1) * 2 ^ (d - 1) + 2 * (d - 1) := by
        rw [mul_comm]
        exact (Nat.mul_le_mul_left _ hP_gt_d).trans hih_AP
      have hexp : (d + 1) * 2 ^ (d - 1) = (d - 1) * 2 ^ (d - 1) + 2 ^ d := by
        have h2 : 2 * 2 ^ (d - 1) = 2 ^ d := by
          conv_rhs => rw [show d = (d - 1) + 1 by omega, pow_succ']
        calc (d + 1) * 2 ^ (d - 1) = (d - 1) * 2 ^ (d - 1) + 2 * 2 ^ (d - 1) := by
              rw [show d + 1 = (d - 1) + 2 by omega, Nat.add_mul]
          _ = (d - 1) * 2 ^ (d - 1) + 2 ^ d := by rw [h2]
      have hquad : 2 * (d - 1) + (d + 1) * (d - 3) + 5 = d ^ 2 := by
        zify [show 1 ≤ d by omega, show 3 ≤ d by omega]
        ring
      have hdist : (d + 1) * (A₀.card + d - 3) =
          (d + 1) * A₀.card + (d + 1) * (d - 3) := by
        rw [show A₀.card + d - 3 = A₀.card + (d - 3) by omega, Nat.mul_add]
      omega
    refine hclose_from_A₁B₁ ?_
    calc A₁.card * B_one.card + (2 * d - 4)
        ≤ A₀.card * 2 + 2 * (d - 2) := by
          have : 2 * d - 4 = 2 * (d - 2) := by omega
          rw [this]
          exact Nat.add_le_add (Nat.mul_le_mul hcard_le' hB₁_le2) le_rfl
      _ = 2 * (A₀.card + (d - 2)) := by ring
      _ ≤ 2 * 2 ^ (d - 1) := Nat.mul_le_mul_left 2 hA₀_gap
      _ = 2 ^ d := by conv_rhs => rw [show d = (d - 1) + 1 by omega, pow_succ']
  rcases eq_or_lt_of_le hk_le_d with hkd | hk_lt_d
  · -- k = d: affDim A₁ = 0 → A₁.card ≤ 1, A₀.card < 2^(d - 1) → B_one.card ≤ 2^(d - 1)
    have haff0 : Module.finrank ℝ (vectorSpan ℝ (A₁ : Set E)) = 0 := by omega
    have hA₁_le1 : A₁.card ≤ 1 := by simpa [haff0] using hA₁_card_ub
    have hA₀_lt_pow : A₀.card < 2 ^ (d - 1) := by
      by_contra! hge
      have hm1 : (d + 1) * 2 ^ (d - 1) ≤ A₀.card * P.card := by
        rw [mul_comm]
        exact Nat.mul_le_mul hge hP_gt_d
      have h2gt : 2 * (d - 1) < 2 * 2 ^ (d - 1) := by
        have h2 : 2 * 2 ^ (d - 1) = 2 ^ d := by
          conv_rhs => rw [show d = (d - 1) + 1 by omega, pow_succ']
        rw [h2]
        exact two_mul_pred_lt_two_pow hd4
      have hexp : (d + 1) * 2 ^ (d - 1) = (d - 1) * 2 ^ (d - 1) + 2 * 2 ^ (d - 1) := by
        rw [show d + 1 = (d - 1) + 2 by omega, Nat.add_mul]
      omega
    have hB₁_le_half : B_one.card ≤ 2 ^ (d - 1) := by
      have hsubB : B_one.card ≤ B'.card :=
        Finset.card_le_card hpart.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      omega
    refine hclose_from_A₁B₁ ?_
    exact (Nat.add_le_add (by simpa using Nat.mul_le_mul hA₁_le1 hB₁_le_half) le_rfl).trans
      hhalf_pow
  -- Remaining range: 2 ≤ k ≤ d - 1
  have hk2_le : 2 ≤ k := hk_ge2
  by_cases haff_lt : Module.finrank ℝ (vectorSpan ℝ (A₁ : Set E)) < d - k
  · have hprod_half : A₁.card * B_one.card ≤ 2 ^ (d - 1) := by
      calc A₁.card * B_one.card ≤ 2 ^ (d - k - 1) * 2 ^ k :=
            Nat.mul_le_mul (hA₁_card_ub.trans (Nat.pow_le_pow_right (by omega) (by omega)))
              hB₁_le_pow
        _ = 2 ^ (d - k - 1 + k) := (pow_add 2 _ _).symm
        _ = 2 ^ (d - 1) := by rw [show d - k - 1 + k = d - 1 by omega]
    exact hclose_from_A₁B₁ ((Nat.add_le_add hprod_half le_rfl).trans hhalf_pow)
  have haff_eq : Module.finrank ℝ (vectorSpan ℝ (A₁ : Set E)) = d - k := by omega
  have hA₁_le_dk : A₁.card ≤ 2 ^ (d - k) := by rwa [haff_eq] at hA₁_card_ub
  -- Project A' orthogonally onto V₁ = span B_one: Z = A'.image V₁.starProjection
  let Z : Finset E := A'.image (fun a ↦ (V₁.starProjection a : E))
  have hB₁_sub_V₁ : (B_one : Set E) ⊆ V₁ := Submodule.subset_span
  have hZ_sub_V₁ : (Z : Set E) ⊆ V₁ := by
    intro z hz
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hz)
    exact V₁.starProjection_apply_mem a
  have h0_Z : (0 : E) ∈ Z := Finset.mem_image.mpr ⟨0, h0A', by simp⟩
  have hspan_Z : Submodule.span ℝ (Z : Set E) = V₁ := by
    refine le_antisymm (Submodule.span_le.mpr hZ_sub_V₁) fun v hv ↦ ?_
    have hv_map : v ∈ Submodule.map (V₁.starProjection : E →ₗ[ℝ] E)
        (Submodule.span ℝ (A' : Set E)) := by
      rw [hsA']
      exact ⟨v, trivial, V₁.eq_starProjection_of_mem_orthogonal hv (by simp)⟩
    rw [Submodule.map_span] at hv_map
    refine Submodule.span_mono ?_ hv_map
    rintro _ ⟨a, ha, rfl⟩
    exact Finset.mem_coe.mpr (Finset.mem_image_of_mem _ ha)
  have hpair_BZ : IsInnerBinaryScalarProductPair ℝ (B_one : Set E) (Z : Set E) := by
    rw [isInnerBinaryScalarProductPair_iff]
    intro b hb z hz
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hz)
    have h0 := V₁.starProjection_inner_eq_zero a b (hB₁_sub_V₁ hb)
    rw [inner_sub_left, real_inner_comm b (V₁.starProjection a : E)] at h0
    rw [(sub_eq_zero.mp h0).symm]
    exact (isInnerBinaryScalarProductPair_iff ℝ).mp hpair' a ha b
      (hpart.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hb)
  have hZ_lb : k + 1 ≤ Z.card := finrank_add_one_le_card_of_span_eq V₁ hZ_sub_V₁ hspan_Z h0_Z
  -- Split on k + 2 ≤ Z.card vs Z.card = k + 1
  rcases eq_or_lt_of_le hZ_lb with hZ_eq | hZ_ge2
  · -- Branch 2: Z.card = k + 1 (simplex dual basis in V₁ + optimal-pivot tie-breaker)
    have hA₁_proj : ∀ a₁ ∈ A₁, (V₁.starProjection a₁ : E) = V₁.starProjection a₁_ref :=
      fun a₁ ha₁ ↦ by
        have horth : a₁ - a₁_ref ∈ V₁ᗮ := by
          rw [Submodule.mem_orthogonal']
          intro w hw
          induction hw using Submodule.span_induction with
          | mem b hb =>
            rw [inner_sub_left]
            rcases hfib_one.1 b hb with h0 | h1
            · rw [h0 a₁ ha₁, h0 a₁_ref ha₁_ref, sub_self]
            · rw [h1 a₁ ha₁, h1 a₁_ref ha₁_ref, sub_self]
          | zero => exact inner_zero_right _
          | add u₁ u₂ _ _ h1 h2 => rw [inner_add_right, h1, h2, add_zero]
          | smul c u _ hu => rw [real_inner_smul_right, hu, mul_zero]
        have hdiff0 : V₁.starProjection (a₁ - a₁_ref) = 0 :=
          V₁.eq_starProjection_of_mem_orthogonal V₁.zero_mem (by simpa using horth)
        rw [map_sub] at hdiff0
        exact sub_eq_zero.mp hdiff0
    have hA₀_lower_sum : 1 + (k - 1) * A₁.card ≤ A₀.card :=
      one_add_pred_mul_sliceOne_le_sliceZero V₁ hd4 hk2_le hk_lt_d hdim rfl hmax' hbdB' ha₁_ref
        hphi_opt' hmu_opt' hr_eq haff_eq rfl hZ_sub_V₁ hspan_Z h0_Z hZ_eq.symm
        (hB₁_sub_V₁ hpart.2.2.2.2.2.2.2.2.2.2.2.2.2.1) hA₁_proj
    -- B_star is nonempty because dim(span B_one) = k < d = dim(span B')
    have hB_star_pos : 1 ≤ B_star.card := by
      by_contra! h0
      have hemp : B_star = ∅ := Finset.card_eq_zero.mp (by omega)
      have hBhat_eq_Bone : B_hat = B_one := by
        have hu : B_star ∪ B_zero ∪ B_one = B_hat := hpart.2.2.2.1
        rwa [hemp, hB₀_emp, Finset.empty_union, Finset.empty_union, eq_comm] at hu
      have hBhat_eq_B' : B_hat = B' :=
        signedFlipFinset_eq_self_of_finrank_eq (by omega) hbd_ne' ha₁_ref (by rw [hr_eq, hdim])
      have hB'_eq_Bone : B' = B_one := hBhat_eq_B'.symm.trans hBhat_eq_Bone
      have hV₁_top : V₁ = ⊤ := by
        change Submodule.span ℝ (B_one : Set E) = ⊤
        rwa [← hB'_eq_Bone]
      have hk_eq_d : k = d := by
        change Module.finrank ℝ V₁ = d
        rw [(congrArg (fun W : Submodule ℝ E ↦ Module.finrank ℝ W) hV₁_top), finrank_top, hdim]
      omega
    -- Finish k = 2 and 3 ≤ k ≤ d - 1
    rcases eq_or_lt_of_le hk2_le with hk2 | hk_ge3
    · -- k = 2
      have hB₁_le4 : B_one.card ≤ 4 := by rw [← hk2] at hB₁_le_pow; simpa using hB₁_le_pow
      have hP₁_le2 : (B_one.image π).card ≤ 2 := by
        have ho_c : B_one.card = 2 * (B_one.image π).card := hpart.2.2.2.2.2.2.2.2.2.2.2.1
        omega
      have hB_star_lb : d - 1 ≤ B_star.card := by
        have hs_c : B_star.card = (B_star.image π).card := hpart.2.2.2.2.2.2.2.2.2.1
        omega
      by_cases hgap2 : 2 ≤ A₀.card - A₁.card
      · refine hclose_from_slack ?_
        calc 2 * d - 4 ≤ 2 * (d - 1) := by omega
          _ ≤ (A₀.card - A₁.card) * B_star.card := Nat.mul_le_mul hgap2 hB_star_lb
      · rw [← hk2, show 2 - 1 = 1 from rfl, one_mul] at hA₀_lower_sum
        have hgap1 : A₀.card - A₁.card = 1 := by omega
        by_cases hBstar_big : 2 * d - 4 ≤ B_star.card
        · refine hclose_from_slack ?_
          rwa [hgap1, one_mul]
        · have hB'_ub : B'.card ≤ 2 * d - 1 := by
            have hB_s : B_star.card + B_zero.card + B_one.card = B'.card := hpart.2.2.2.2.1
            omega
          have hA₁_le_d2 : A₁.card ≤ 2 ^ (d - 2) := by rwa [← hk2] at hA₁_le_dk
          have hA'_ub : A'.card ≤ 2 ^ (d - 1) + 1 := by
            have : 2 * 2 ^ (d - 2) = 2 ^ (d - 1) := by
              conv_rhs => rw [show d - 1 = (d - 2) + 1 by omega, pow_succ']
            omega
          exact (Nat.mul_le_mul hA'_ub hB'_ub).trans (two_pow_pred_succ_mul_two_mul_pred_le hd4)
    · -- 3 ≤ k ≤ d - 1: 1 + 2 * A₁.card ≤ A₀.card
      have hgap_lb : 1 + A₁.card ≤ A₀.card - A₁.card := by
        have hm : 2 * A₁.card ≤ (k - 1) * A₁.card := Nat.mul_le_mul_right _ (by omega)
        omega
      by_cases hgap_big : 2 * d - 4 ≤ A₀.card - A₁.card
      · refine hclose_from_slack ?_
        calc 2 * d - 4 ≤ (A₀.card - A₁.card) * 1 := by omega
          _ ≤ (A₀.card - A₁.card) * B_star.card := Nat.mul_le_mul_left _ hB_star_pos
      · have hA'_small : A'.card ≤ 6 * d - 17 := by omega
        calc A'.card * B'.card ≤ A'.card * A'.card := Nat.mul_le_mul_left _ hB'_card_le
          _ ≤ (6 * d - 17) * (6 * d - 17) := Nat.mul_le_mul hA'_small hA'_small
          _ = (6 * d - 17) ^ 2 := (sq _).symm
          _ ≤ d * 2 ^ d + 2 * d := by
              rcases eq_or_lt_of_le hd4 with hd_eq4 | hd5
              · rw [← hd_eq4]; decide
              · exact six_mul_sub_seventeen_sq_le hd5
  · -- Branch 1: k + 2 ≤ Z.card (Kupavskii–Weltge on (B_one, Z) in V₁)
    obtain ⟨B_V, Z_V, hcB, hcZ, hspB, hspZ, hpV⟩ :=
      exists_submodule_binaryPair V₁ hB₁_sub_V₁ hZ_sub_V₁ rfl hspan_Z hpair_BZ
    have hkw_V₁ : B_one.card * Z.card ≤ (k + 1) * 2 ^ k := by
      rw [← hcB, ← hcZ]
      exact hpV.card_mul_le_succ_finrank_two_pow hspB hspZ
    have hB₁_k2 : B_one.card * (k + 2) ≤ (k + 1) * 2 ^ k :=
      (Nat.mul_le_mul_left _ hZ_ge2).trans hkw_V₁
    have hB₁_even : B_one.card = 2 * (B_one.image π).card := hpart.2.2.2.2.2.2.2.2.2.2.2.1
    refine hclose_from_A₁B₁ ?_
    have hprod_le : A₁.card * B_one.card ≤ 2 ^ (d - k) * B_one.card :=
      Nat.mul_le_mul_right _ hA₁_le_dk
    rcases eq_or_lt_of_le hk2_le with hk2 | hk_ge3
    · -- k = 2: B_one.card * 4 ≤ 12 and B_one.card even → B_one.card ≤ 2
      have hB₁_le2 : B_one.card ≤ 2 := by
        rw [← hk2] at hB₁_k2
        omega
      calc A₁.card * B_one.card + (2 * d - 4)
          ≤ 2 ^ (d - 2) * 2 + (2 * d - 4) := by
            rw [← hk2] at hprod_le
            exact Nat.add_le_add (hprod_le.trans (Nat.mul_le_mul_left _ hB₁_le2)) le_rfl
        _ = 2 ^ (d - 1) + (2 * d - 4) := by
            rw [show 2 ^ (d - 2) * 2 = 2 ^ (d - 1) by
              rw [mul_comm]; conv_rhs => rw [show d - 1 = (d - 2) + 1 by omega, pow_succ']]
        _ ≤ 2 ^ d := hhalf_pow
    · -- 3 ≤ k ≤ d - 1
      rcases lt_or_ge d 6 with hd_lt6 | hd6
      · -- d ∈ {4, 5}, k ∈ [3, d - 1]
        have hd45 : d = 4 ∨ d = 5 := by omega
        rcases hd45 with hd_eq4 | hd_eq5
        · -- d = 4, k = 3
          have hk3 : k = 3 := by omega
          rw [hk3] at hB₁_k2
          rw [hd_eq4, hk3] at hprod_le
          rw [hd_eq4]
          norm_num at hB₁_k2 hprod_le ⊢
          omega
        · -- d = 5, k ∈ {3, 4}
          have hk3_le : 3 ≤ k := hk_ge3
          rcases eq_or_lt_of_le hk3_le with hk3 | hk4
          · rw [← hk3] at hB₁_k2
            rw [hd_eq5, ← hk3] at hprod_le
            rw [hd_eq5]
            norm_num at hB₁_k2 hprod_le ⊢
            omega
          · have hk4' : k = 4 := by omega
            rw [hk4'] at hB₁_k2
            rw [hd_eq5, hk4'] at hprod_le
            rw [hd_eq5]
            norm_num at hB₁_k2 hprod_le ⊢
            omega
      · -- d ≥ 6, 3 ≤ k ≤ d - 1
        have hmul_k2 : (k + 2) * (2 ^ (d - k) * B_one.card + (2 * d - 4)) ≤
            (k + 2) * 2 ^ d := by
          have h1 : (k + 2) * (2 ^ (d - k) * B_one.card) ≤ (k + 1) * 2 ^ d := by
            calc (k + 2) * (2 ^ (d - k) * B_one.card)
                = 2 ^ (d - k) * (B_one.card * (k + 2)) := by ring
              _ ≤ 2 ^ (d - k) * ((k + 1) * 2 ^ k) := Nat.mul_le_mul_left _ hB₁_k2
              _ = (k + 1) * (2 ^ (d - k) * 2 ^ k) := by ring
              _ = (k + 1) * 2 ^ d := by rw [← pow_add, show d - k + k = d by omega]
          have h2 : (k + 2) * (2 * d - 4) ≤ 2 ^ d :=
            two_pow_ge_mul_two_sub_four hd6 (by omega)
          calc (k + 2) * (2 ^ (d - k) * B_one.card + (2 * d - 4))
              = (k + 2) * (2 ^ (d - k) * B_one.card) + (k + 2) * (2 * d - 4) := Nat.mul_add _ _ _
            _ ≤ (k + 1) * 2 ^ d + 2 ^ d := Nat.add_le_add h1 h2
            _ = (k + 2) * 2 ^ d := by ring
        have hstep := Nat.le_of_mul_le_mul_left hmul_k2 (by omega)
        exact (Nat.add_le_add hprod_le le_rfl).trans hstep

end CodimOneSliceStability

/-! ### 2. Strong induction proof of Kupavskii–Tsarev and public consequences -/

section MainTheorems

private lemma kupavskiiTsarev_strong_ind :
    ∀ (d : ℕ) {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E],
      Module.finrank ℝ E = d →
      ∀ {A B : Finset E},
        Submodule.span ℝ (A : Set E) = ⊤ →
        Submodule.span ℝ (B : Set E) = ⊤ →
        IsInnerBinaryScalarProductPair ℝ (A : Set E) (B : Set E) →
        d + 2 ≤ A.card → d + 2 ≤ B.card →
        A.card * B.card ≤ d * 2 ^ d + 2 * d := by
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro E _ _ _ hdim A B hspanA hspanB hpair hA hB
    by_cases hd2 : d ≤ 2
    · exact False.elim
        (kupavskiiTsarev_of_finrank_le_two (hdim ▸ hd2) hspanA hspanB hpair
          (hdim ▸ hA) (hdim ▸ hB))
    · classical
      have hd3 : 3 ≤ d := by omega
      have hd1 : 1 ≤ Module.finrank ℝ E := by omega
      obtain ⟨A', B', b_d, hsA', hsB', hmax', hmul', hmin', hBA', hbdB', hbd_ne', hcard_le',
        hphi_opt', hmu_opt'⟩ := exists_optimal_maximalInnerBinaryPair hd1 hspanA hspanB hpair
      have hB'_lb : d + 2 ≤ B'.card := (le_min hA hB).trans hmin'
      have hpair' := hmax'.isInnerBinaryScalarProductPair ℝ
      have h0A' : (0 : E) ∈ A' := hmax'.zero_mem_left
      have h0B' : (0 : E) ∈ B' := hmax'.zero_mem_right
      have hbd_bin : ∀ a ∈ A', ⟪a, b_d⟫ = 0 ∨ ⟪a, b_d⟫ = 1 :=
        fun a ha ↦ (isInnerBinaryScalarProductPair_iff ℝ).mp hpair' a ha b_d hbdB'
      obtain ⟨a₁_ref, ha₁_ref⟩ := binarySliceOne_nonempty_of_span_top hsA' hbd_bin hbd_ne'
      let A₀ := binarySliceZero A' b_d
      let A₁ := binarySliceOne A' b_d
      let B_hat := signedFlipFinset A₀ A₁ B' a₁_ref
      let U₀ : Submodule ℝ E := Submodule.span ℝ (A₀ : Set E)
      let P := B_hat.image (orthLineProj b_d)
      let Y := P.image U₀.starProjection
      obtain ⟨hA₀_sub, hY_sub, hA₀_span, hY_span, _, _, hpair_Y, hr_le⟩ :
          (A₀ : Set E) ⊆ U₀ ∧ (Y : Set E) ⊆ U₀ ∧
            Submodule.span ℝ (A₀ : Set E) = U₀ ∧
            Submodule.span ℝ (Y : Set E) = U₀ ∧
            (0 : E) ∈ A₀ ∧ (0 : E) ∈ Y ∧
            IsInnerBinaryScalarProductPair ℝ (A₀ : Set E) (Y : Set E) ∧
            Module.finrank ℝ U₀ ≤ Module.finrank ℝ E - 1 :=
        projectedPair_in_span_sliceZero hsA' hsB' hpair' h0A' h0B' hbdB' hbd_ne' ha₁_ref
      set r := Module.finrank ℝ U₀
      rw [hdim] at hr_le
      -- Split into Case 1 (r ≤ d - 3), Case 2 (r = d - 2), and Case 3 (r = d - 1)
      by_cases hr_d1 : r = d - 1
      · refine hmul'.trans (card_mul_le_of_finrank_sliceZero_eq_sub_one hd3 hdim hsA' hsB' hmax'
          hB'_lb hBA' hbdB' hbd_ne' ha₁_ref hcard_le' hphi_opt' hmu_opt' hr_d1 ?_)
        intro X_U Y_U hsX hsY hpU hcX hcY
        exact ih (d - 1) (by omega) hr_d1 hsX hsY hpU hcX hcY
      · by_cases hr_d2 : r = d - 2
        · refine hmul'.trans
            (PaperLib.Convex.card_mul_le_of_finrank_sliceZero_eq_sub_two
              hd3 hdim hsA' hsB' hmax' hBA' hbdB' hbd_ne' hcard_le' hphi_opt' hr_d2 ?_)
          intro X_U Y_U hsX hsY hpU hcX hcY
          exact ih (d - 2) (by omega) hr_d2 hsX hsY hpU hcX hcY
        · -- Case 1: r ≤ d - 3 (Kupavskii–Weltge on U₀ already gives ≤ d * 2 ^ d)
          have hr_le3 : r + 1 ≤ d - 2 := by omega
          obtain ⟨X_U, Y_U, hcX, hcY, hspX, hspY, hpU⟩ :=
            exists_submodule_binaryPair U₀ hA₀_sub hY_sub hA₀_span hY_span hpair_Y
          have hkw_U₀ : A₀.card * Y.card ≤ (r + 1) * 2 ^ r := by
            rw [← hcX, ← hcY]
            have h := hpU.card_mul_le_succ_finrank_two_pow hspX hspY
            exact h
          have hclaim3 : P.card ≤ 2 ^ (Module.finrank ℝ E - 1 - r) * Y.card :=
            (card_image_orthLineProj_le hsA' hsB' hmax' hbdB' hbd_ne' ha₁_ref hphi_opt').2
          rw [hdim] at hclaim3
          have hterm1 : 2 * A₀.card * P.card ≤ (d - 2) * 2 ^ d := by
            calc 2 * A₀.card * P.card
                ≤ 2 * A₀.card * (2 ^ (d - 1 - r) * Y.card) := Nat.mul_le_mul_left _ hclaim3
              _ = 2 * 2 ^ (d - 1 - r) * (A₀.card * Y.card) := by ring
              _ ≤ 2 * 2 ^ (d - 1 - r) * ((r + 1) * 2 ^ r) := Nat.mul_le_mul_left _ hkw_U₀
              _ = (r + 1) * (2 ^ 1 * 2 ^ (d - 1 - r) * 2 ^ r) := by ring
              _ = (r + 1) * 2 ^ (1 + (d - 1 - r) + r) := by rw [← pow_add, ← pow_add]
              _ = (r + 1) * 2 ^ d := by rw [show 1 + (d - 1 - r) + r = d by omega]
              _ ≤ (d - 2) * 2 ^ d := Nat.mul_le_mul_right _ hr_le3
          let B_zero := projZeroDoubles A₀ B_hat b_d
          let B_one := projOneDoubles A₀ B_hat b_d
          have hA₁_le_A₀ : A₁.card ≤ A₀.card := hcard_le'
          have hslack : A'.card * B'.card + (A₀.card - A₁.card) * (projSingletons B_hat b_d).card =
              2 * A₀.card * P.card + A₁.card * (B_zero.card + B_one.card) :=
            card_mul_add_slack_eq hsA' hsB' hpair' h0B' hbdB' hbd_ne' ha₁_ref hcard_le'
          obtain ⟨hc5_1, hc5_0⟩ :
              A₁.card * B_one.card ≤ 2 ^ Module.finrank ℝ E ∧
                A₀.card * (B_zero.card + 2) ≤ 2 ^ Module.finrank ℝ E :=
            card_slice_mul_doubles_le hsA' hsB' hpair' h0B' hbdB' hbd_ne' ha₁_ref
          rw [hdim] at hc5_1 hc5_0
          have hB₀_ub : A₀.card * B_zero.card ≤ 2 ^ d :=
            (Nat.mul_le_mul_left _ (Nat.le_add_right _ 2)).trans hc5_0
          have hprod_ub : A'.card * B'.card ≤ d * 2 ^ d := by
            have hdist : A₁.card * (B_zero.card + B_one.card) ≤
                A₀.card * B_zero.card + A₁.card * B_one.card := by
              rw [Nat.left_distrib]
              exact Nat.add_le_add_right (Nat.mul_le_mul_right _ hA₁_le_A₀) _
            have htop : (d - 2) * 2 ^ d + 2 ^ d + 2 ^ d = d * 2 ^ d := by
              calc (d - 2) * 2 ^ d + 2 ^ d + 2 ^ d = (d - 2 + 2) * 2 ^ d := by ring
                _ = d * 2 ^ d := by rw [show d - 2 + 2 = d by omega]
            omega
          exact hmul'.trans (hprod_ub.trans (Nat.le_add_right _ _))

/-- **Kupavskii–Tsarev Stability Theorem for Binary Scalar Products** (A. Kupavskii and D. Tsarev,
*Stability for binary scalar products*, European Journal of Combinatorics **135** (2026), 104376):
if `A, B : Finset E` each span a finite-dimensional real inner product space `E` of dimension `d`,
form an inner binary scalar product pair, and satisfy `d + 2 ≤ A.card` and `d + 2 ≤ B.card`, then
`A.card * B.card ≤ d * 2 ^ d + 2 * d`. -/
theorem kupavskiiTsarev_binaryScalarProduct_card_mul_le {E : Type u}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {A B : Finset E}
    (hspanA : Submodule.span ℝ (A : Set E) = ⊤)
    (hspanB : Submodule.span ℝ (B : Set E) = ⊤)
    (hpair : IsInnerBinaryScalarProductPair ℝ (A : Set E) (B : Set E))
    (hA : Module.finrank ℝ E + 2 ≤ A.card) (hB : Module.finrank ℝ E + 2 ≤ B.card) :
    A.card * B.card ≤ Module.finrank ℝ E * 2 ^ Module.finrank ℝ E + 2 * Module.finrank ℝ E :=
  kupavskiiTsarev_strong_ind (Module.finrank ℝ E) rfl hspanA hspanB hpair hA hB

private lemma two_mul_le_two_pow {d : ℕ} (hd : 1 ≤ d) : 2 * d ≤ 2 ^ d := by
  induction d with
  | zero => omega
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · decide
    · have hk2 : 2 ≤ 2 ^ k := by
        have := Nat.one_le_two_pow (n := k - 1)
        rw [show 2 ^ k = 2 * 2 ^ (k - 1) by
          conv_lhs => rw [← Nat.sub_add_cancel hk, pow_succ']]
        omega
      have := ih hk
      rw [pow_succ']
      omega

/-- **Kupavskii–Weltge Binary Scalar Product Bound** (A. Kupavskii and S. Weltge, *Binary scalar
products*, Journal of Combinatorial Theory, Series B **156** (2022), 18–30): for any
finite-dimensional real inner product space `E` of dimension `d` and any spanning inner binary
scalar product pair `A, B : Finset E`,
`A.card * B.card ≤ (d + 1) * 2 ^ d`. -/
theorem kupavskiiWeltge_binaryScalarProduct_card_mul_le {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {A B : Finset E}
    (hspanA : Submodule.span ℝ (A : Set E) = ⊤)
    (hspanB : Submodule.span ℝ (B : Set E) = ⊤)
    (hpair : IsInnerBinaryScalarProductPair ℝ (A : Set E) (B : Set E)) :
    A.card * B.card ≤ (Module.finrank ℝ E + 1) * 2 ^ Module.finrank ℝ E := by
  set d := Module.finrank ℝ E
  by_cases hd2 : d ≤ 2
  · exact kupavskiiWeltge_of_finrank_le_two hd2 hspanA hspanB hpair
  · have hd1 : 1 ≤ d := by omega
    have hA_ub := hpair.symm.card_le_two_pow hspanB
    have hB_ub := hpair.card_le_two_pow hspanA
    by_cases hAs : A.card ≤ d + 1
    · exact Nat.mul_le_mul hAs hB_ub
    · by_cases hBs : B.card ≤ d + 1
      · calc A.card * B.card ≤ 2 ^ d * (d + 1) := Nat.mul_le_mul hA_ub hBs
          _ = (d + 1) * 2 ^ d := Nat.mul_comm _ _
      · have hkt := kupavskiiTsarev_binaryScalarProduct_card_mul_le hspanA hspanB hpair
          (by omega) (by omega)
        have h2d := two_mul_le_two_pow hd1
        calc A.card * B.card ≤ d * 2 ^ d + 2 * d := hkt
          _ ≤ d * 2 ^ d + 2 ^ d := Nat.add_le_add_left h2d _
          _ = (d + 1) * 2 ^ d := by ring

private lemma span_image_withLp_symm {d : ℕ} {S : Finset (Fin d → ℝ)}
    (hspan : Submodule.span ℝ (S : Set (Fin d → ℝ)) = ⊤) :
    Submodule.span ℝ ((S.image (WithLp.equiv 2 (Fin d → ℝ)).symm :
      Finset (EuclideanSpace ℝ (Fin d))) : Set (EuclideanSpace ℝ (Fin d))) = ⊤ := by
  let f : (Fin d → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
    (EuclideanSpace.equiv (Fin d) ℝ).symm.toLinearEquiv
  have hf : (((S.image (WithLp.equiv 2 (Fin d → ℝ)).symm :
      Finset (EuclideanSpace ℝ (Fin d))) : Set (EuclideanSpace ℝ (Fin d)))) =
      (f : (Fin d → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) '' (S : Set (Fin d → ℝ)) := by
    ext y; simp [f]
  rw [hf, ← Submodule.map_span, hspan, Submodule.map_top, LinearEquiv.range]

private lemma pair_image_withLp_symm {d : ℕ} {A B : Finset (Fin d → ℝ)}
    (hpair : IsBinaryScalarProductPair (A : Set (Fin d → ℝ)) (B : Set (Fin d → ℝ))) :
    IsInnerBinaryScalarProductPair ℝ
      ((A.image (WithLp.equiv 2 (Fin d → ℝ)).symm : Finset (EuclideanSpace ℝ (Fin d))) :
        Set (EuclideanSpace ℝ (Fin d)))
      ((B.image (WithLp.equiv 2 (Fin d → ℝ)).symm : Finset (EuclideanSpace ℝ (Fin d))) :
        Set (EuclideanSpace ℝ (Fin d))) := by
  rw [isInnerBinaryScalarProductPair_euclideanSpace_iff, isBinaryScalarProductPair_iff]
  rintro _ ⟨_, ha, rfl⟩ _ ⟨_, hb, rfl⟩
  rcases Finset.mem_image.mp ha with ⟨x, hx, rfl⟩
  rcases Finset.mem_image.mp hb with ⟨y, hy, rfl⟩
  exact (isBinaryScalarProductPair_iff.mp hpair) x hx y hy

/-- Coordinate `dotProduct` form of the Kupavskii–Tsarev stability theorem on `Fin d → ℝ`. -/
theorem kupavskiiTsarev_dotProduct_card_mul_le {d : ℕ} {A B : Finset (Fin d → ℝ)}
    (hspanA : Submodule.span ℝ (A : Set (Fin d → ℝ)) = ⊤)
    (hspanB : Submodule.span ℝ (B : Set (Fin d → ℝ)) = ⊤)
    (hpair : IsBinaryScalarProductPair (A : Set (Fin d → ℝ)) (B : Set (Fin d → ℝ)))
    (hA : d + 2 ≤ A.card) (hB : d + 2 ≤ B.card) :
    A.card * B.card ≤ d * 2 ^ d + 2 * d := by
  classical
  have hA_card : (A.image (WithLp.equiv 2 (Fin d → ℝ)).symm).card = A.card :=
    Finset.card_image_of_injective _ (WithLp.equiv 2 (Fin d → ℝ)).symm.injective
  have hB_card : (B.image (WithLp.equiv 2 (Fin d → ℝ)).symm).card = B.card :=
    Finset.card_image_of_injective _ (WithLp.equiv 2 (Fin d → ℝ)).symm.injective
  have hkt := kupavskiiTsarev_binaryScalarProduct_card_mul_le
    (span_image_withLp_symm hspanA) (span_image_withLp_symm hspanB)
    (pair_image_withLp_symm hpair)
    (by rw [hA_card, finrank_euclideanSpace_fin]; exact hA)
    (by rw [hB_card, finrank_euclideanSpace_fin]; exact hB)
  rwa [hA_card, hB_card, finrank_euclideanSpace_fin] at hkt

/-- Coordinate `dotProduct` form of the Kupavskii–Weltge bound on `Fin d → ℝ`. -/
theorem kupavskiiWeltge_dotProduct_card_mul_le {d : ℕ} {A B : Finset (Fin d → ℝ)}
    (hspanA : Submodule.span ℝ (A : Set (Fin d → ℝ)) = ⊤)
    (hspanB : Submodule.span ℝ (B : Set (Fin d → ℝ)) = ⊤)
    (hpair : IsBinaryScalarProductPair (A : Set (Fin d → ℝ)) (B : Set (Fin d → ℝ))) :
    A.card * B.card ≤ (d + 1) * 2 ^ d := by
  classical
  have hA_card : (A.image (WithLp.equiv 2 (Fin d → ℝ)).symm).card = A.card :=
    Finset.card_image_of_injective _ (WithLp.equiv 2 (Fin d → ℝ)).symm.injective
  have hB_card : (B.image (WithLp.equiv 2 (Fin d → ℝ)).symm).card = B.card :=
    Finset.card_image_of_injective _ (WithLp.equiv 2 (Fin d → ℝ)).symm.injective
  have hkw := kupavskiiWeltge_binaryScalarProduct_card_mul_le
    (span_image_withLp_symm hspanA) (span_image_withLp_symm hspanB)
    (pair_image_withLp_symm hpair)
  rwa [hA_card, hB_card, finrank_euclideanSpace_fin] at hkw

end MainTheorems

end Convex
